import { spawn } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import type { Engine } from "./roles.ts";

/** A parsed line of the CLI's JSON output and when it arrived (ms since epoch), kept for tracing. */
export type Event = { t: number; e: any };
export type Turn = { ok: boolean; text: string; structured?: any; tokens: number; error?: string; limited?: { resetAt?: number }; events?: Event[]; model?: string };
type Opts = { prompt: string; mcpArgs?: string[]; web?: boolean; schema?: object; model?: string; effort?: string; timeoutMs: number; signal: AbortSignal; onEvent?: (ev: Event) => void };

/** A plan's usage or rate limit, as opposed to a turn that failed on its own. Checked against error text only. */
// Claude Code's wording varies: "usage limit reached|<epoch>", "You've hit your 5-hour limit · resets 12:10pm (America/Los_Angeles) · out of usage credits".
const LIMIT = /usage limit|hit your [\w -]*limit|out of usage credits|rate[ _-]?limit|usage_limit|too many requests|\b429\b|resource[ _]exhausted|quota/i;
function limited(t: Turn): Turn {
  if (t.ok || !t.error || !LIMIT.test(t.error)) return t;
  const epoch = t.error.match(/\|(\d{10})\b/)?.[1]; // Claude's "usage limit reached|<unix seconds>"
  if (epoch) return { ...t, limited: { resetAt: Number(epoch) * 1000 } };
  // "resets 12:10pm": the next time the local clock reads that (this machine runs in the plan's time zone).
  const m = t.error.match(/resets\s+(\d{1,2})(?::(\d{2}))?\s*(am|pm)/i);
  if (!m) return { ...t, limited: {} };
  const d = new Date(); d.setHours((Number(m[1]) % 12) + (m[3].toLowerCase() === "pm" ? 12 : 0), Number(m[2] ?? 0), 0, 0);
  // A time already past means the reset hasn't reached the plan yet: try again in 10 minutes rather than tomorrow.
  return { ...t, limited: { resetAt: d.getTime() > Date.now() ? d.getTime() : Date.now() + 10 * 60_000 } };
}
/** Plan sign-in only: API keys are removed so a run can never silently bill the API. */
function childEnv() {
  const env = { ...process.env };
  for (const k of ["ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN", "OPENAI_API_KEY", "CODEX_API_KEY", "BASETEN_API_KEY", "DATABASE_URL", "SWARM_KEY", "BRAINTRUST_API_KEY", "GEMINI_API_KEY", "GOOGLE_API_KEY", "GOOGLE_APPLICATION_CREDENTIALS"]) delete env[k];
  return env;
}
function run(cmd: string, args: string[], o: Opts, prep?: (cwd: string) => void): Promise<{ out: string; err: string; code: number | null; timedOut: boolean; events: Event[] }> {
  return new Promise((resolve) => {
    const cwd = mkdtempSync(join(tmpdir(), "swarm-"));
    prep?.(cwd);
    const p = spawn(cmd, args, { cwd, env: childEnv(), stdio: ["pipe", "pipe", "pipe"] });
    let out = "", err = "", timedOut = false, pending = "";
    const events: Event[] = [];
    const lines = (d: string) => { pending += d; const parts = pending.split("\n"); pending = parts.pop() ?? ""; for (const l of parts) { let ev: Event; try { ev = { t: Date.now(), e: JSON.parse(l) }; } catch { continue; /* log line */ } events.push(ev); try { o.onEvent?.(ev); } catch { /* tracing only */ } } };
    const stop = () => { p.kill("SIGTERM"); setTimeout(() => p.kill("SIGKILL"), 5000).unref(); };
    const t = setTimeout(() => { timedOut = true; stop(); }, o.timeoutMs);
    o.signal.addEventListener("abort", stop, { once: true });
    p.stdout.on("data", (d) => { out += d; lines(String(d)); }); p.stderr.on("data", (d) => (err += d));
    p.on("error", (e) => (err += String(e)));
    p.on("close", (code) => { clearTimeout(t); o.signal.removeEventListener("abort", stop); lines("\n"); rmSync(cwd, { recursive: true, force: true }); resolve({ out, err, code, timedOut, events }); });
    p.stdin.on("error", () => {}); p.stdin.end(o.prompt);
  });
}
async function claude(o: Opts): Promise<Turn> {
  // stream-json, so a turn cut off by the time limit still reports the tokens it used up to that point.
  const args = ["-p", "--restricted", "--strict-mcp-config", "--no-session-persistence", "--output-format", "stream-json", "--verbose", "--permission-prompts", "none", "--tools", o.web ? "WebSearch,WebFetch" : ""];
  const allowed = o.web ? ["WebSearch", "WebFetch"] : [];
  if (o.mcpArgs) { args.push("--mcp-config", JSON.stringify({ mcpServers: { board: { command: process.execPath, args: o.mcpArgs } } })); allowed.push("mcp__board"); }
  if (allowed.length) args.push("--allowedTools", allowed.join(","));
  if (o.model) args.push("--model", o.model);
  if (o.effort) args.push("--effort", o.effort);
  if (o.schema) args.push("--json-schema", JSON.stringify(o.schema));
  const r = await run("claude", args, o);
  const count = (u: any = {}) => (u.input_tokens ?? 0) + (u.cache_creation_input_tokens ?? 0) + (u.output_tokens ?? 0);
  const perMessage = new Map<string, number>(); // one entry per model call; a message's blocks repeat its usage
  let j: any;
  for (const line of r.out.split("\n")) {
    try {
      const e = JSON.parse(line);
      if (e.type === "assistant" && e.message?.id) perMessage.set(e.message.id, count(e.message.usage));
      if (e.type === "result") j = e;
    } catch { /* partial last line */ }
  }
  const partial = [...perMessage.values()].reduce((a, b) => a + b, 0);
  const model = r.events.find((x) => x.e.type === "system")?.e.model, events = r.events;
  if (!j) return limited({ ok: false, text: "", tokens: partial, error: r.timedOut ? "timed out" : (r.err || r.out).slice(-600), events, model });
  return limited({ ok: !j.is_error && r.code === 0, text: j.result ?? "", structured: j.structured_output, tokens: count(j.usage) || partial, error: j.is_error ? String(j.result) : r.code ? (r.err || "exit " + r.code).slice(-600) : undefined, events, model });
}
// Codex's --json output reports usage only when a turn completes, so a turn cut off by the time limit reports none.
// Its session log (~/.codex/sessions/YYYY/MM/DD/rollout-<time>-<thread id>.jsonl) records cumulative usage after
// every model call, so a timed-out turn is charged the last count there. 0 if the log can't be found.
export function codexLogged(threadId: string | undefined, started: number): number {
  if (!threadId) return 0;
  const home = process.env.CODEX_HOME ?? join(homedir(), ".codex");
  for (const d of new Set([new Date(started), new Date()].map((x) => [x.getFullYear(), String(x.getMonth() + 1).padStart(2, "0"), String(x.getDate()).padStart(2, "0")].join("/")))) {
    const dir = join(home, "sessions", d);
    const f = existsSync(dir) && readdirSync(dir).find((n) => n.endsWith(`${threadId}.jsonl`));
    if (!f) continue;
    let u: any;
    for (const line of readFileSync(join(dir, f), "utf8").split("\n")) {
      if (!line.includes('"token_count"')) continue;
      try { const p = JSON.parse(line).payload; if (p?.type === "token_count" && p.info?.total_token_usage) u = p.info.total_token_usage; } catch { /* partial last line */ }
    }
    return u ? (u.input_tokens ?? 0) - (u.cached_input_tokens ?? 0) + (u.output_tokens ?? 0) : 0;
  }
  return 0;
}
async function codex(o: Opts): Promise<Turn> {
  // Not --ephemeral: the session log is how a timed-out turn's usage is known (see codexLogged).
  const args = ["exec", "--ignore-user-config", "--skip-git-repo-check", "-s", "read-only", "--json", "-c", "features.shell_tool=false", "-c", "features.apps=false", "-c", "web_search=\"disabled\""];
  if (o.mcpArgs) args.push("-c", `mcp_servers.board.command=${JSON.stringify(process.execPath)}`, "-c", `mcp_servers.board.args=${JSON.stringify(o.mcpArgs)}`, "-c", "mcp_servers.board.tool_timeout_sec=780", "-c", 'mcp_servers.board.default_tools_approval_mode="approve"');
  if (o.model) args.push("-m", o.model);
  if (o.effort) args.push("-c", `model_reasoning_effort=${JSON.stringify(o.effort)}`);
  if (o.schema) args.push("--output-schema", "response.json");
  const started = Date.now();
  const r = await run("codex", [...args, "-"], o, (cwd) => {
    if (o.schema) writeFileSync(join(cwd, "response.json"), JSON.stringify(o.schema));
  });
  let text = "", tokens = 0, error: string | undefined, threadId: string | undefined, completed = false;
  for (const line of r.out.split("\n")) {
    try {
      const e = JSON.parse(line);
      if (e.type === "thread.started") threadId = e.thread_id;
      if (e.type === "turn.completed") completed = true;
      if (e.type === "item.completed" && e.item?.type === "agent_message") text = e.item.text;
      if (e.type === "turn.completed") tokens += (e.usage.input_tokens ?? 0) - (e.usage.cached_input_tokens ?? 0) + (e.usage.output_tokens ?? 0);
      if (e.type === "turn.failed" || e.type === "error") error = JSON.stringify(e.error ?? e.message);
    } catch { /* non-JSON log line */ }
  }
  if (!completed) tokens = codexLogged(threadId, started);
  let structured: unknown;
  if (o.schema && completed) {
    try { structured = JSON.parse(text); } catch { error ??= "Invalid coordinator JSON"; }
  }
  return limited({ ok: r.code === 0 && completed && !error && !r.timedOut, text, structured, tokens, error: r.timedOut ? "timed out" : error ?? (r.code ? r.err.slice(-600) : undefined), events: r.events, model: o.model });
}
// Gemini via Google's Antigravity CLI (agy), signed in to a Google AI plan. agy has built-in web search that no
// permission rule covers, so each turn runs as a custom agent whose tool list is empty: it keeps only the MCP tools
// (call_mcp_tool, list_resources, read_resource) and manage_task. Verified 2026-12-08: no search, URL fetch, browser,
// shell or file reads. Permission rules (per run via --settings, nothing global) allow the board and deny the rest.
const GEMINI_SETTINGS = JSON.stringify({ allowNonWorkspaceAccess: false, permissions: { allow: ["mcp(board/*)"], deny: ["command(*)", "write_file(*)", "read_file(*)", "read_url(*)", "execute_url(*)"] } });
async function gemini(o: Opts): Promise<Turn> {
  if (o.web) throw new Error("gemini engine: web access is not supported");
  const prep = (cwd: string) => {
    mkdirSync(join(cwd, ".agents", "agents"), { recursive: true });
    if (o.mcpArgs) writeFileSync(join(cwd, ".agents", "mcp_config.json"), JSON.stringify({ mcpServers: { board: { command: process.execPath, args: o.mcpArgs, timeoutSeconds: 800 } } }));
    writeFileSync(join(cwd, ".agents", "agents", "bench.md"), "---\nname: bench\ndescription: benchmark agent with board tools only\ntools: []\nsubagent: false\n---\nYou are a careful research agent. Your only tools are the board server's MCP tools.\n");
  };
  // The model name carries the effort (gemini-4-neon-high); --effort is passed only for a bare model name.
  const args = ["-p", o.prompt, "--agent", "bench", "--output-format", "stream-json", "--disable-slash-commands", "--settings", GEMINI_SETTINGS, "--print-timeout", `${Math.ceil(o.timeoutMs / 60_000) + 1}m`];
  if (o.model) args.push("--model", o.model);
  if (o.effort && !(o.model ?? "").endsWith("-" + o.effort)) args.push("--effort", o.effort);
  if (o.schema) args.push("--json-schema", JSON.stringify(o.schema));
  const r = await run("agy", args, { ...o, prompt: "" }, prep);
  // Usage: input_tokens excludes cache reads (reported separately) and output_tokens includes thinking, so
  // input + output matches the other engines (new input + output, cache re-reads excluded). Reported per model call
  // on finished agent_response steps, so a timed-out turn is charged what it used up to the cut-off.
  const count = (u: any = {}) => (u.input_tokens ?? 0) + (u.output_tokens ?? 0);
  let partial = 0, res: any, model: string | undefined;
  for (const { e } of r.events) {
    if (e.event === "init") model = e.init?.model;
    const s = e.step_update;
    if (s?.step_type === "agent_response" && s.state === "DONE") partial += count(s.usage);
    if (e.event === "result") res = e.result;
  }
  if (!res) return limited({ ok: false, text: "", tokens: partial, error: r.timedOut ? "timed out" : (r.err || r.out).slice(-600), events: r.events, model });
  const ok = res.status === "SUCCESS" && r.code === 0 && !r.timedOut;
  let structured: any;
  if (o.schema) try { structured = JSON.parse(res.response); } catch { /* not JSON */ }
  const denied = res.denied_actions?.length ? `denied: ${JSON.stringify(res.denied_actions)}` : undefined;
  return limited({ ok, text: res.response ?? "", structured, tokens: count(res.usage) || partial, error: r.timedOut ? "timed out" : ok ? denied : String(res.error ?? (r.err || "exit " + r.code)).slice(-600), events: r.events, model });
}
export const engines: Record<Engine, (o: Opts) => Promise<Turn>> = { claude, codex, gemini };
