// npm run swarm -- <question-id> [--rounds 3] [--minutes 60] [--max-tokens 1500000] [--only name,name]
//   experiments: [--arm swarm|independent|solo|no-skeptic|no-coordinator|best-of|leaderless] [--k 5] [--solo-engine codex|claude|gemini] [--team-engine claude|codex|gemini|mixed] [--blind] [--no-early-stop]
//                [--experiment <tag>] [--setup <label>] [--seed <n>] [--max-wait-hours 12] [--no-report]
//   models: [--claude-model claude-opus-5-5] [--claude-effort high] [--codex-model gpt-6.2-astra] [--codex-effort high] [--gemini-model gemini-4-neon-high]
//   tracing: on when BRAINTRUST_API_KEY is set (see trace.ts); [--no-trace] turns it off
// --experiment groups runs for the scoring scripts.
import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import type { Contribution, Question } from "../lib/types.ts";
import { engines, type Turn } from "./engines.ts";
import { explain } from "./explain.ts";
import { tracer } from "./trace.ts";
import { AGENTS, PEER_NAMES, RECALL_BRIEF, SOLO, benchAgent, copies, peers, blind, coordinatorPrompt, coordinatorSchema, turnPrompt, type Agent, type Engine } from "./roles.ts";

const here = dirname(fileURLToPath(import.meta.url));
const envFile = join(here, "../.env.local");
if (existsSync(envFile)) process.loadEnvFile(envFile);
const { values: v, positionals: [qid] } = parseArgs({ allowPositionals: true, options: {
  rounds: { type: "string", default: "3" }, minutes: { type: "string", default: "75" }, "turn-minutes": { type: "string", default: "30" }, "max-tokens": { type: "string", default: "1500000" }, only: { type: "string" },
  arm: { type: "string", default: "swarm" }, "solo-engine": { type: "string", default: "codex" }, "team-engine": { type: "string" }, k: { type: "string", default: "5" }, blind: { type: "boolean", default: false }, "no-early-stop": { type: "boolean", default: false },
  experiment: { type: "string" }, setup: { type: "string" }, seed: { type: "string" }, "max-wait-hours": { type: "string", default: "12" }, "no-report": { type: "boolean", default: false },
  "claude-model": { type: "string", default: "claude-opus-5-5" }, "claude-effort": { type: "string", default: "high" },
  "codex-model": { type: "string", default: "gpt-6.2-astra" }, "codex-effort": { type: "string", default: "high" }, "gemini-model": { type: "string", default: "gemini-4-neon-high" }, "gemini-effort": { type: "string", default: "high" }, "no-trace": { type: "boolean", default: false },
} });
// Models are pinned explicitly: without this the CLIs fall back to their own defaults (Codex: a fast model with no reasoning effort).
const models: Record<Engine, { model: string; effort: string }> = { claude: { model: v["claude-model"], effort: v["claude-effort"] }, codex: { model: v["codex-model"], effort: v["codex-effort"] }, gemini: { model: v["gemini-model"], effort: v["gemini-effort"] } };
const num = (s: string, name: string) => { const n = Number(s); if (!(n > 0) || !Number.isFinite(n)) throw new Error(`--${name} must be a positive number`); return n; };
const rounds = num(v.rounds, "rounds"), minutes = num(v.minutes, "minutes"), turnMin = num(v["turn-minutes"], "turn-minutes"), maxTokens = num(v["max-tokens"], "max-tokens"), maxWait = v["max-wait-hours"] === "0" ? 0 : num(v["max-wait-hours"], "max-wait-hours") * 3_600_000;
if (!qid) throw new Error("usage: npm run swarm -- <question-id>");
if (!Number.isInteger(rounds) || rounds > 1000) throw new Error("--rounds must be an integer from 1 to 1000");
const ARMS = ["swarm", "independent", "solo", "no-skeptic", "no-coordinator", "best-of", "leaderless"] as const;
const arm = v.arm as (typeof ARMS)[number];
if (!ARMS.includes(arm)) throw new Error(`--arm must be one of ${ARMS.join(", ")}`);
const soloEngine = v["solo-engine"] as Engine;
if (!Object.hasOwn(engines, soloEngine)) throw new Error("--solo-engine must be claude, codex or gemini");
// --team-engine puts every team member, coordinator included, on one model family (default: the mixed team in roles.ts).
// "mixed" gives best-of/leaderless teams the designed team's split: 3 Claude and 2 Codex, alternating.
const teamArg = v["team-engine"], mixed = teamArg === "mixed";
const teamEngine = mixed ? undefined : (teamArg as Engine | undefined);
if (teamEngine && !Object.hasOwn(engines, teamEngine)) throw new Error("--team-engine must be claude, codex, gemini or mixed");
const MIX: Engine[] = ["claude", "codex", "claude", "codex", "claude"];
const coordEngine: Engine = teamEngine ?? "claude";
if (!process.env.SWARM_KEY) throw new Error("Run npm run init-local in harness/ to create .env.local.");
const API = process.env.API_URL ?? "http://127.0.0.1:3001";
async function api<T = any>(method: string, path: string, body?: unknown): Promise<T> {
  const r = await fetch(API + path, { method, headers: { authorization: `Bearer ${process.env.SWARM_KEY}`, "content-type": "application/json" }, body: body ? JSON.stringify(body) : undefined });
  const j = await r.json().catch(() => ({})); if (!r.ok) throw new Error(`${method} ${path}: ${r.status} ${(j as any).error ?? ""}`); return j as T;
}
const original = await api<Question>("GET", `/api/questions/${qid}`);
const question = v.blind ? blind(original) : original;
const bench = original.source === "swarmbench"; // "improve the number": scored by our checker, not by Lean

// Setups for the experiment. "swarm" is the normal configuration.
// best-of: k copies of the solo agent, each alone. leaderless: k identical agents on one board from the start, no coordinator.
const k = num(v.k, "k");
if (!Number.isInteger(k) || k > PEER_NAMES.length) throw new Error(`--k must be an integer from 1 to ${PEER_NAMES.length}`);
if ((arm === "best-of" || arm === "leaderless") && !teamEngine && !mixed) throw new Error(`--arm ${arm} needs --team-engine`);
const alone = arm === "independent" || arm === "solo" || arm === "best-of", open = arm === "leaderless";
const useCoordinator = arm === "swarm" || arm === "no-skeptic";
let agents: Agent[] = arm === "solo" ? [SOLO(soloEngine)] : arm === "best-of" ? copies(k, teamEngine ?? "claude", bench) : arm === "leaderless" ? peers(k, teamEngine ?? "claude", bench) : AGENTS.filter((a) => arm !== "no-skeptic" || a.name !== "skeptic");
if (bench) agents = agents.map(benchAgent);
if (teamEngine && arm !== "solo") agents = agents.map((a) => ({ ...a, engine: teamEngine }));
if (mixed && (arm === "best-of" || arm === "leaderless")) agents = agents.map((a, i) => ({ ...a, engine: MIX[i % MIX.length] }));
if (v.blind) agents = agents.map((a) => (a.web ? { ...a, web: false, brief: RECALL_BRIEF } : a)); // the web would find the answer
agents = agents.filter((a) => !v.only || v.only.split(",").includes(a.name));
if (!agents.length) throw new Error("--only matched no agents");
const experiment = v.experiment ? { experiment: v.experiment, setup: v.setup ?? arm, arm, blind: v.blind, seed: v.seed ?? null, early_stop: !v["no-early-stop"], team_engine: teamArg ?? null, ...(arm === "best-of" || arm === "leaderless" ? { k } : {}) } : {};
const team = [...agents.map((a) => ({ name: a.name, role: a.role, engine: a.engine })), ...(useCoordinator ? [{ name: "coordinator", role: "coordinator", engine: coordEngine }] : [])];
const { id: runId } = await api("POST", "/api/runs", { question_id: qid, config: { rounds, minutes, maxTokens, agents: team, models, ...experiment } });
console.log(`run ${runId}: ${API}/runs/${runId}${v.experiment ? ` [${arm}${v.blind ? ", blind" : ""}]` : ""} (claude ${models.claude.model}/${models.claude.effort}, codex ${models.codex.model}/${models.codex.effort}, gemini ${models.gemini.model})`);
const setup = v.setup ?? arm;
const tr = tracer({ enabled: !v["no-trace"], experiment: v.experiment, setup, name: `${qid} · ${setup}`,
  input: { problem: qid, title: original.title, setup, arm, seed: v.seed ?? null, run_id: runId },
  metadata: { models, rounds, minutes, max_tokens: maxTokens, turn_minutes: turnMin, blind: v.blind, team } });

// The run's clock stops while any turn waits out a plan limit, so a limit does not shorten the run.
let deadline = Date.now() + minutes * 60_000, waiting = 0, waitStart = 0;
const abort = new AbortController();
const tick = setInterval(() => { if (!waiting && Date.now() >= deadline) abort.abort(); }, 5000);
tick.unref();
let solvedRun = false, roundsRun = 0;
let interrupted = false, tokens = 0, summary = "", followUps: string[] = [], assignments: Record<string, string> = {}, stop = "", status: "done" | "stopped" | "failed" = "done";
const byEngine: Record<Engine, number> = { claude: 0, codex: 0, gemini: 0 };
const waits: { who: string; minutes: number }[] = [];
type Scores = { goal: "max" | "min"; record: number; best: { score: number; agent: string; round: number } | null; submissions: number; valid: number };
const curve: { round: number; tokens: number; best: number | null }[] = [];
process.on("SIGINT", () => { interrupted = true; abort.abort(); });
process.on("SIGTERM", () => { interrupted = true; abort.abort(); });
const limit = () => Math.max(1000, Math.min(turnMin * 60_000, deadline - Date.now()));
const missed: string[] = [];
const over = () => interrupted ? "stopped by user" : Date.now() >= deadline ? `time cap (${minutes} min)` : tokens >= maxTokens ? `token cap (${maxTokens})` : "";
const note = (n: string, engine: Engine, t: Turn) => { tokens += t.tokens; byEngine[engine] += t.tokens; console.log(`  ${n}: ${t.ok ? "ok" : "FAILED " + t.error} (${t.tokens} tokens) ${t.text.slice(0, 160).replace(/\n/g, " ")}`); };
const sleep = (ms: number) => new Promise<void>((r) => { const t = setTimeout(r, ms); abort.signal.addEventListener("abort", () => { clearTimeout(t); r(); }, { once: true }); });
const stats = () => ({ tokens_by_engine: byEngine, estimated_tokens: estimated, rate_limit_waits: waits, ...(waits.length ? { rate_limited: true } : {}), curve });

/** One turn. If the plan's limit is hit, wait for it to reset and run the turn again from the start.
 *  A retried turn may repeat posts from the attempt that was cut off, so the run is flagged rate_limited. */
// The CLIs report usage only when a turn finishes, so a timed-out turn would count as free. Charge it at the engine's
// observed rate in this run (tokens per minute of finished turns; a conservative default before any finish), flagged as estimated.
const rate: Record<Engine, { tokens: number; ms: number }> = { claude: { tokens: 0, ms: 0 }, codex: { tokens: 0, ms: 0 }, gemini: { tokens: 0, ms: 0 } };
let estimated = 0;
// Default before any turn of that engine has finished in this run. Codex never reports usage mid-turn; 3,200/min is
// GPT-6.2-Astra at high effort as measured in study1 (2026-12-05). Claude reports usage as it goes, so this rarely applies.
const DEFAULT_RATE: Record<Engine, number> = { claude: 5000, codex: 3200, gemini: 5000 };
const perMinute = (e: Engine) => rate[e].ms > 0 ? rate[e].tokens / (rate[e].ms / 60_000) : DEFAULT_RATE[e];
type Ctx = { role: string; span?: ReturnType<NonNullable<typeof tr>["round"]> };
async function turn(who: string, engine: Engine, o: Omit<Parameters<(typeof engines)["claude"]>[0], "timeoutMs" | "signal" | "model" | "effort">, ctx: Ctx): Promise<Turn> {
  for (let waited = 0; ; ) {
    const t0 = Date.now();
    const live = tr?.turnStart(ctx.span, { who, role: ctx.role, engine, ...models[engine], prompt: o.prompt, t0 });
    const t = await engines[engine]({ ...o, ...models[engine], timeoutMs: limit(), signal: abort.signal, onEvent: live?.event });
    live?.done(t, Date.now());
    if (t.ok && t.tokens > 0) { rate[engine].tokens += t.tokens; rate[engine].ms += Date.now() - t0; }
    if (t.error === "timed out" && t.tokens === 0) { t.tokens = Math.round(perMinute(engine) * (Date.now() - t0) / 60_000); estimated += t.tokens; }
    if (!t.limited || abort.signal.aborted) return t;
    if (waited >= maxWait) return { ...t, error: `plan limit reached (waited ${maxWait / 3_600_000} h)` };
    note(`${who} [${engine}] hit the plan limit`, engine, t);
    const ms = Math.min(maxWait - waited, t.limited.resetAt ? Math.max(60_000, t.limited.resetAt - Date.now() + 60_000) : 15 * 60_000);
    console.log(`  ${who}: waiting ${Math.round(ms / 60_000)} min for the ${engine} limit to reset`);
    if (waiting++ === 0) waitStart = Date.now();
    await sleep(ms);
    if (--waiting === 0) deadline += Date.now() - waitStart;
    waited += ms; waits.push({ who, minutes: Math.round(ms / 60_000) });
    if (abort.signal.aborted) return { ok: false, error: "interrupted", text: "", tokens: 0 };
  }
}

try {
  for (let round = 1; round <= rounds && !stop; round++) {
    console.log(`round ${round}`);
    const rs = tr?.round(round); roundsRun = round;
    try {
    await api("PATCH", `/api/runs/${runId}`, { round });
    const turns = await Promise.all(agents.map(async (a) => {
      const t = await turn(a.name, a.engine, { prompt: turnPrompt(question, a, round, assignments[a.name], alone, open), mcpArgs: [join(here, "mcp.ts"), API, runId, qid, String(round), a.name, a.role, alone ? "alone" : open ? "open" : ""], web: a.web }, { role: a.role, span: rs });
      note(`${a.name} [${a.engine}]`, a.engine, t); if (!t.ok) missed.push(`${a.name} round ${round}`); return t;
    }));
    // For puzzles, progress is measured by the checker: did the best valid score improve this round?
    let scores: Scores | undefined, improved = false;
    if (bench) {
      scores = await api<Scores>("GET", `/api/runs/${runId}/submissions`);
      const before = curve.at(-1)?.best ?? null, now = scores.best?.score ?? null;
      improved = now !== null && (before === null || (scores.goal === "max" ? now > before : now < before));
      curve.push({ round, tokens, best: now });
      console.log(`  best ${now ?? "none"} (record ${scores.record}; ${scores.valid}/${scores.submissions} valid submissions)`);
    } else curve.push({ round, tokens, best: null }); // Lean runs: tokens at the end of each round (scoring uses the proof's round)
    await api("PATCH", `/api/runs/${runId}`, { tokens, config: stats() });
    stop = over(); if (stop) { status = "stopped"; break; }
    // A turn that timed out may still have posted or submitted, so only turns that failed outright count here.
    if (turns.every((t) => !t.ok && t.error !== "timed out")) { status = "failed"; stop = "every agent failed"; break; }
    const { board } = await api<{ board: Contribution[] }>("GET", `/api/runs/${runId}`);
    // A round with no posts ends the run, unless a turn was cut off by the time limit (it may simply have run out of time).
    if (!bench && !board.some((c) => c.round === round) && !turns.some((t) => t.error === "timed out")) { stop = "nothing was posted this round"; break; }
    // Only the server-side Lean check can end a run early, never the coordinator's opinion.
    const solved = board.some((x) => x.code_kind === "lean" && x.check_status === "passed");
    if (solved) solvedRun = true;
    if (useCoordinator) {
      const c = await turn("coordinator", coordEngine, { prompt: coordinatorPrompt(question, round, board.map(({ check_output, ...c }) => ({ ...c, check_output: check_output?.slice(0, 1500) })), agents, scores), schema: coordinatorSchema(agents) }, { role: "coordinator", span: rs });
      note(`coordinator [${coordEngine}]`, coordEngine, c);
      curve[curve.length - 1].tokens = tokens; // coordinator work is part of this round
      const d = c.structured;
      if (!c.ok || !d) { status = "failed"; stop = "coordinator failed"; break; }
      summary = d.summary; followUps = d.follow_ups.slice(0, 20); assignments = d.assignments;
      await api("PATCH", `/api/runs/${runId}`, { tokens, summary: summary.slice(0, 20_000), follow_ups: followUps.map((f) => f.slice(0, 1000)), config: { ...stats(), [`progress_round_${round}`]: d.progress } });
      if (!bench && !solved && !d.progress && !v["no-early-stop"]) { stop = "no progress this round"; break; }
    }
    if (bench && !improved && !v["no-early-stop"]) { stop = "best score did not improve this round"; break; }
    if (solved) stop = "a Lean submission passed the check; awaiting human review";
    else if ((stop = over())) status = "stopped";
    } finally { if (rs) { try { rs.log({ metadata: { best: curve.at(-1)?.best ?? null, tokens_so_far: tokens } }); rs.end(); } catch { /* tracing only */ } } }
  }
  stop ||= `finished ${rounds} round${rounds === 1 ? "" : "s"}`;
} catch (e) { status = "failed"; stop = String(e).slice(0, 400); }
abort.abort(); clearInterval(tick);
if (missed.length) stop += `. Turns that failed or timed out (timed-out turns are charged the tokens they used, or an estimate if unknown): ${missed.join(", ")}`;
await api("PATCH", `/api/runs/${runId}`, { status, stop_reason: stop.slice(0, 500), tokens, config: stats() });
if (tr) {
  // Same scoring as bench/table.ts: the best answer as of the last round that finished within the token cap.
  const within = curve.filter((p) => p.tokens <= maxTokens), scored = (within.length ? within.at(-1) : curve[0])?.best ?? null;
  const toBest = bench ? curve.find((p) => p.best === scored && scored !== null)?.tokens : solvedRun ? tokens : undefined;
  const scores: Record<string, number> = {}, metrics: Record<string, number> = { tokens, claude_tokens: byEngine.claude, codex_tokens: byEngine.codex, gemini_tokens: byEngine.gemini, estimated_tokens: estimated, rounds: roundsRun };
  if (toBest !== undefined) metrics.tokens_to_best = toBest;
  if (bench) {
    const dir = process.env.SWARMBENCH_DIR ?? join(here, "../../problems"), f = join(dir, qid.slice(3), "baseline", "score.json");
    const base = existsSync(f) ? Number(JSON.parse(readFileSync(f, "utf8")).score) : NaN, sc = await api<Scores>("GET", `/api/runs/${runId}/submissions`).catch(() => undefined);
    if (sc && Number.isFinite(base)) {
      const sign = sc.goal === "max" ? 1 : -1, gap = scored === null ? 0 : (sign * (scored - base)) / (sign * (sc.record - base));
      scores.gap_closed = Math.max(0, Math.min(1, gap)); metrics.gap_closed_raw = gap;
      scores.beat_record = scored !== null && sign * (scored - sc.record) > 0 ? 1 : 0;
    }
    if (scored !== null) metrics.best = scored;
  } else scores.solved = solvedRun ? 1 : 0;
  await tr.finish({ output: { status, stop_reason: stop, best: scored, solved: bench ? undefined : solvedRun, run_id: runId }, scores, metrics, metadata: { status } });
}
if (!interrupted && status !== "failed" && !v["no-report"] && !bench) await explain(runId, API).then((t) => { return api("PATCH", `/api/runs/${runId}`, { config: { explainer_tokens: t } }); })
  .catch((e) => console.error("explainer failed:", String(e).slice(0, 300)));
console.log(`${status}: ${stop} (${tokens} tokens; claude ${byEngine.claude}, codex ${byEngine.codex}${byEngine.gemini ? `, gemini ${byEngine.gemini}` : ""}${waits.length ? `; waited for plan limits ${waits.reduce((s, w) => s + w.minutes, 0)} min` : ""})\n\n${summary}`);
process.exit(status === "failed" ? 1 : 0);
