// Optional Braintrust tracing for swarm runs. On when BRAINTRUST_API_KEY is set (and --no-trace is not given).
// Runs with --experiment go to the Braintrust experiment "<tag> · <setup>" in project BRAINTRUST_PROJECT (default
// "swarm-studies"), one row per run, so setups can be compared side by side; other runs go to the project's logs.
// Span tree: run → round N → agent turn → model calls and tool calls, built live from the CLIs' JSON event streams
// as events arrive, so a run can be watched while it happens. Tracing never affects a run: every Braintrust call is
// wrapped so a failure only logs a warning.
import { init, initLogger, type Span } from "braintrust";
import type { Event, Turn } from "./engines.ts";

const sec = (ms: number) => ms / 1000;
const clip = (x: unknown, n = 20_000) => (typeof x === "string" && x.length > n ? x.slice(0, n) + `… [${x.length - n} more characters]` : x);
let warned = false;
function safe<T>(f: () => T): T | undefined {
  try { return f(); } catch (e) { if (!warned) { warned = true; console.log(`  (tracing error, continuing without it: ${String(e).slice(0, 200)})`); } }
}

type TurnInfo = { who: string; role: string; engine: string; model?: string; effort?: string; prompt: string; t0: number };
/** A turn being traced live: feed it the CLI's events as they arrive, then the finished turn. */
export type LiveTurn = { event(ev: Event): void; done(t: Turn, t1: number): void };
export type Tracer = {
  round(n: number): Span | undefined;
  turnStart(parent: Span | undefined, o: TurnInfo): LiveTurn | undefined;
  finish(o: { output: Record<string, unknown>; scores: Record<string, number>; metrics: Record<string, number>; metadata?: Record<string, unknown> }): Promise<void>;
};

export function tracer(o: { enabled: boolean; experiment?: string; setup?: string; name: string; input: Record<string, unknown>; metadata: Record<string, unknown> }): Tracer | undefined {
  if (!o.enabled || !process.env.BRAINTRUST_API_KEY) return;
  const project = process.env.BRAINTRUST_PROJECT ?? "swarm-studies";
  const target = safe(() => o.experiment
    ? init({ project, experiment: `${o.experiment} · ${o.setup}`, update: true, setCurrent: false, metadata: { study: o.experiment, setup: o.setup }, gitMetadataSettings: { collect: "none" } })
    : initLogger({ projectName: project, setCurrent: false }));
  if (!target) return;
  const root = safe(() => target.startSpan({ name: o.name, type: "eval", event: { input: o.input, metadata: o.metadata } }));
  if (!root) return;
  return {
    round: (n) => safe(() => root.startSpan({ name: `round ${n}`, type: "task" })),
    turnStart: (parent, t) => safe(() => liveTurn(parent ?? root, t)),
    async finish(f) {
      safe(() => { root.log({ output: f.output, scores: f.scores, metrics: f.metrics, metadata: f.metadata }); root.end(); });
      await Promise.resolve(safe(() => target.flush())).catch((e) => console.log(`  (tracing flush failed: ${String(e).slice(0, 200)})`));
    },
  };
}

function liveTurn(parent: Span, o: TurnInfo): LiveTurn {
  const span = parent.startSpan({ name: `${o.who} [${o.engine}]`, type: "task", startTime: sec(o.t0),
    event: { input: clip(o.prompt), metadata: { agent: o.who, role: o.role, engine: o.engine, model: o.model, effort: o.effort } } });
  const handler = o.engine === "claude" ? claudeLive(span, o.t0) : o.engine === "gemini" ? geminiLive(span, o.t0) : codexLive(span, o.t0);
  return {
    event: (ev) => safe(() => handler.event(ev)),
    done: (t, t1) => safe(() => {
      handler.close(t1);
      span.log({ output: t.structured ?? clip(t.text), metrics: { tokens: t.tokens }, metadata: { ok: t.ok, error: t.error ?? null, model: t.model ?? o.model } });
      span.end({ endTime: sec(t1) });
    }),
  };
}

// Claude's stream-json: each assistant event carries one content block of a model call (blocks of one call share the
// message id; a new id means the previous call is complete). Tool results come back in later "user" events, matched
// by tool_use_id.
function claudeLive(parent: Span, t0: number) {
  let last = t0, cur: { id: string; span: Span; blocks: any[]; usage?: any; model?: string; end: number } | undefined, n = 0;
  const tools = new Map<string, Span>();
  const closeCall = () => {
    if (!cur) return;
    const u = cur.usage ?? {};
    cur.span.log({ output: cur.blocks.map((b) => b.type === "tool_use" ? { tool_use: b.name, input: b.input } : b.type === "thinking" ? { thinking: clip(b.thinking) } : { text: clip(b.text) }),
      metadata: { model: cur.model },
      metrics: { prompt_tokens: (u.input_tokens ?? 0) + (u.cache_creation_input_tokens ?? 0) + (u.cache_read_input_tokens ?? 0), completion_tokens: u.output_tokens ?? 0, prompt_cached_tokens: u.cache_read_input_tokens ?? 0 } });
    cur.span.end({ endTime: sec(cur.end) });
    cur = undefined;
  };
  return {
    event({ t, e }: Event) {
      if (e.type === "assistant" && e.message?.id) {
        if (cur?.id !== e.message.id) { closeCall(); cur = { id: e.message.id, span: parent.startSpan({ name: `model call ${++n}`, type: "llm", startTime: sec(last) }), blocks: [], model: e.message.model, end: t }; }
        const c = cur!;
        c.end = t; c.usage = e.message.usage ?? c.usage;
        for (const b of e.message.content ?? []) {
          c.blocks.push(b);
          if (b.type === "tool_use") tools.set(b.id, parent.startSpan({ name: b.name, type: "tool", startTime: sec(t), event: { input: b.input } }));
        }
      }
      if (e.type === "user") for (const b of e.message?.content ?? []) {
        const s = b?.type === "tool_result" && tools.get(b.tool_use_id);
        if (!s) continue;
        s.log({ output: clip(typeof b.content === "string" ? b.content : JSON.stringify(b.content ?? null)), metadata: { error: !!b.is_error } });
        s.end({ endTime: sec(t) }); tools.delete(b.tool_use_id);
      }
      last = t;
    },
    close(t1: number) {
      closeCall();
      for (const s of tools.values()) { s.log({ metadata: { error: "turn ended before the tool returned" } }); s.end({ endTime: sec(t1) }); }
      tools.clear();
    },
  };
}

// Codex's --json: items (reasoning, agent messages, MCP tool calls, ...) with item.started / item.completed events.
function codexLive(parent: Span, t0: number) {
  let last = t0;
  const open = new Map<string, Span>();
  const spanFor = (it: any, start: number) => it.type === "mcp_tool_call"
    ? parent.startSpan({ name: it.tool ?? "tool", type: "tool", startTime: sec(start), event: { input: it.arguments } })
    : parent.startSpan({ name: it.type === "agent_message" ? "message" : String(it.type), type: "llm", startTime: sec(start) });
  return {
    event({ t, e }: Event) {
      const it = e.item;
      if (e.type === "item.started" && it?.id) open.set(it.id, spanFor(it, t));
      if (e.type === "item.completed" && it) {
        const s = open.get(it.id) ?? spanFor(it, last);
        if (it.type === "mcp_tool_call") s.log({ output: clip(JSON.stringify(it.result ?? it.error ?? null)), metadata: { server: it.server, status: it.status } });
        else s.log({ output: clip(it.text ?? JSON.stringify(it)) });
        s.end({ endTime: sec(t) }); open.delete(it.id);
      }
      if (e.type === "turn.completed" && e.usage) parent.log({ metrics: { prompt_tokens: e.usage.input_tokens ?? 0, prompt_cached_tokens: e.usage.cached_input_tokens ?? 0, completion_tokens: e.usage.output_tokens ?? 0 } });
      last = t;
    },
    close(t1: number) {
      for (const s of open.values()) { s.log({ metadata: { error: "turn ended before this finished" } }); s.end({ endTime: sec(t1) }); }
      open.clear();
    },
  };
}

// Antigravity's stream-json: numbered steps (agent_response = one model call, with usage when DONE; tool = one tool
// call, ACTIVE then DONE or ERROR). Response text arrives as text_delta pieces.
function geminiLive(parent: Span, t0: number) {
  let last = t0;
  const open = new Map<number, { span: Span; text: string }>();
  return {
    event({ t, e }: Event) {
      const s = e.step_update;
      if (!s || (s.step_type !== "agent_response" && s.step_type !== "tool")) { last = t; return; }
      let cur = open.get(s.step_index);
      if (!cur) {
        const tool = s.step_type === "tool";
        const name = tool ? (s.tool_info?.parameters?.ToolName ?? s.tool_name ?? "tool") : "model call";
        cur = { span: parent.startSpan({ name, type: tool ? "tool" : "llm", startTime: sec(tool ? t : last), event: tool ? { input: s.tool_info?.parameters?.Arguments ?? s.tool_info?.parameters } : undefined }), text: "" };
        open.set(s.step_index, cur);
      }
      if (s.text_delta) cur.text += s.text_delta;
      if (s.state === "DONE" || s.state === "ERROR") {
        if (s.step_type === "tool") cur.span.log({ output: clip(String(s.tool_info?.output ?? JSON.stringify(s.tool_info?.error ?? null))), metadata: { error: s.state === "ERROR" } });
        else { const u = s.usage ?? {}; cur.span.log({ output: clip(cur.text), metrics: { prompt_tokens: (u.input_tokens ?? 0) + (u.cache_read_tokens ?? 0), prompt_cached_tokens: u.cache_read_tokens ?? 0, completion_tokens: u.output_tokens ?? 0 } }); }
        cur.span.end({ endTime: sec(t) }); open.delete(s.step_index);
      }
      last = t;
    },
    close(t1: number) {
      for (const c of open.values()) { c.span.log({ metadata: { error: "turn ended before this finished" } }); c.span.end({ endTime: sec(t1) }); }
      open.clear();
    },
  };
}
