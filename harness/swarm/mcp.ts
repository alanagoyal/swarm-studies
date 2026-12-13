// MCP server handed to each swarm agent. It is the agent's only way to write anything.
import { existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { McpServer } from "@modelcontextprotocol/sdk/server/mcp.js";
import { StdioServerTransport } from "@modelcontextprotocol/sdk/server/stdio.js";
import { Agent, fetch } from "undici";
import { z } from "zod";
import { KINDS, type Contribution } from "../lib/types.ts";

// Node's fetch gives up after 5 minutes without response headers ("fetch failed"). A Lean check can wait longer than
// that in the server's queue when several agents check at once, so only our own 13-minute limit applies.
const patient = new Agent({ headersTimeout: 0, bodyTimeout: 0 });

const [API, runId, questionId, round, agent, role, alone] = process.argv.slice(2);
const envFile = join(dirname(fileURLToPath(import.meta.url)), "../.env.local");
if (existsSync(envFile)) process.loadEnvFile(envFile);
const call = async (path: string, body?: unknown) => {
  const r = await fetch(API + path, { method: body ? "POST" : "GET", headers: { authorization: `Bearer ${process.env.SWARM_KEY}`, "content-type": "application/json" }, body: body ? JSON.stringify(body) : undefined, signal: AbortSignal.timeout(780_000), dispatcher: patient });
  return r.json() as Promise<any>;
};
const text = (v: unknown) => ({ content: [{ type: "text" as const, text: typeof v === "string" ? v : JSON.stringify(v, null, 1) }] });
// Round 1 is independent: each agent sees only its own posts until everyone has posted. "alone" keeps it that way every round;
// "open" (leaderless arm) shows everything from the start.
const visible = async () => ((await call(`/api/runs/${runId}`)).board as Contribution[]).filter((c) => alone === "open" || (Number(round) > 1 && alone !== "alone") || c.agent === agent);

const server = new McpServer({ name: "board", version: "0.1.0" });
server.registerTool("read_board", { description: "List the swarm's shared board: ids, kinds, titles, check status, objections.", inputSchema: {} }, async () =>
  text((await visible()).map((c) => ({ id: c.id, round: c.round, by: `${c.agent} (${c.role})`, kind: c.kind, title: c.title, takeaway: c.takeaway, builds_on: c.builds_on, objects_to: c.objects_to, check: c.check_status, objections: c.objections }))));
server.registerTool("read_entry", { description: "Read one board entry in full, including code and check output.", inputSchema: { id: z.string() } }, async ({ id }) =>
  text((await visible()).find((c) => c.id === id) ?? "not found or not visible yet"));
const bench = questionId.startsWith("sb-"); // Construction problem: answers go to our checker
const me = { agent, round: Number(round), alone: alone === "alone" };
// The server shows everyone's answers from round 2 on; an "open" agent sees them in round 1 too, so ask as if it were round 2.
const seeAs = { ...me, round: alone === "open" ? Math.max(2, me.round) : me.round };
server.registerTool("run_python", { description: `Run a Python 3.12 script in an isolated sandbox (no network, 120s). sympy, numpy, networkx, z3, pysat, ortools available. Scratch only: not stored.${bench ? " /tmp/best.json holds the best valid answer you can currently see (JSON), or null." : ""}`, inputSchema: { code: z.string() } }, async ({ code }) =>
  text(await call("/api/sandbox", { kind: "python", code, question_id: questionId, ...(bench ? { run_id: runId, ...seeAs } : {}) })));
if (bench) {
  server.registerTool("submit", {
    description: "Submit an answer to the problem's official checker and get back {valid, score, reason, improved}. Only valid submissions count; the run is scored by the best one. Give EITHER candidate (the answer as JSON text) OR code (a Python script, run in the same sandbox with /tmp/best.json available, whose stdout is the answer JSON, or whose last stdout line is). Prefer code for large answers.",
    inputSchema: { candidate: z.string().optional(), code: z.string().optional() },
  }, async (a) => text(await call(`/api/runs/${runId}/submissions`, { ...me, ...a })));
  server.registerTool("best", { description: "The goal, the best known result, the best valid score you can currently see (and who found it), and your own recent submissions.", inputSchema: {} }, async () =>
    text(await call(`/api/runs/${runId}/submissions?agent=${encodeURIComponent(agent)}&round=${seeAs.round}&alone=${alone === "alone" ? 1 : 0}`)));
} else server.registerTool("check_lean", { description: "Check a full Lean 4 file against the question's formal statement. Scratch only: not stored.", inputSchema: { code: z.string() } }, async ({ code }) =>
  text(await call("/api/sandbox", { kind: "lean", code, question_id: questionId })));
server.registerTool("post", {
  description: "Post to the board. Attach python code that asserts what you claim, or a Lean file, and the server runs it and records the result. kind=objection requires objects_to.",
  inputSchema: { kind: z.enum(KINDS), title: z.string().describe("Under 100 characters, plain words where possible."), takeaway: z.string().max(600).describe("One or two sentences for a curious reader who is not a mathematician: what you found and why it matters here. No jargon, no LaTeX, no overclaiming."), body: z.string().describe("Markdown with $LaTeX$. State exactly what is established and what is not."), builds_on: z.array(z.string()).optional(), objects_to: z.string().optional(), code_kind: z.enum(["python", "lean"]).optional(), code: z.string().optional() },
}, async (a) => text(await call(`/api/runs/${runId}/contributions`, { ...a, round: Number(round), agent, role })));
await server.connect(new StdioServerTransport());
