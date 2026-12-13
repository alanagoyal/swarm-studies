import { z } from "zod";
import { authorized, deny } from "../../../../../lib/auth.ts";
import { better, check, task, type Verdict } from "../../../../../lib/bench.ts";
import { getRun, newId } from "../../../../../lib/data.ts";
import { q } from "../../../../../lib/db.ts";
import { runPython } from "../../../../../lib/sandbox.ts";
import { best, bestCandidate, subs, view, visible, type Sub } from "../../../../../lib/submissions.ts";
type P = { params: Promise<{ id: string }> };
const Body = z.object({ agent: z.string().min(1).max(100), round: z.number().int().min(1).max(1000), alone: z.boolean().default(false),
  candidate: z.string().max(5_000_000).optional(), code: z.string().max(200_000).optional() }).strict()
  .refine((b) => !!b.candidate !== !!b.code, "give exactly one of candidate or code");
export async function POST(req: Request, { params }: P) {
  if (!authorized(req)) return deny();
  const b = Body.safeParse(await req.json().catch(() => null));
  if (!b.success) return Response.json({ error: z.prettifyError(b.error) }, { status: 400 });
  const run = await getRun((await params).id), t = run && task(run.question_id);
  if (!run || !t) return Response.json({ error: "no such run, or not a puzzle" }, { status: 404 });
  if (run.status !== "running") return Response.json({ error: `run is ${run.status}` }, { status: 409 });
  const d = b.data;
  let candidate = d.candidate ?? "", v: Verdict | undefined;
  if (d.code) {
    // The agent's code runs in the Python sandbox and prints the candidate; it can read the best visible one from /tmp/best.json.
    const r = await runPython(d.code, req.signal, 120_000, { "/tmp/best.json": await bestCandidate(run.id, t, d.agent, d.round, d.alone) });
    const out = (r.stdout ?? "").trim();
    if (r.status !== "passed") v = { valid: false, score: null, reason: `your code failed: ${r.output.slice(-800)}` };
    else candidate = (() => { try { JSON.parse(out); return out; } catch { return out.split("\n").pop() ?? ""; } })();
  }
  v ??= await check(run.question_id, candidate);
  const prev = best(t, (await subs(run.id)).filter((s) => visible(s, d.agent, d.round, d.alone)));
  const id = newId("s");
  await q("insert into submissions(id, run_id, round, agent, valid, score, reason, candidate) values ($1,$2,$3,$4,$5,$6,$7,$8)",
    [id, run.id, d.round, d.agent, v.valid, v.score, v.reason, v.valid ? candidate : candidate.slice(0, 20_000)]);
  const improved = v.valid && v.score !== null && better(t.goal, v.score, prev?.score);
  return Response.json({ id, ...v, improved, best_before: view(prev), goal: t.goal, record: t.record }, { status: 201 });
}

/** ?agent=&round=&alone=1 gives what that agent may see; no agent gives the whole run (for the runner). */
export async function GET(req: Request, { params }: P) {
  if (!authorized(req)) return deny();
  const run = await getRun((await params).id), t = run && task(run.question_id);
  if (!run || !t) return Response.json({ error: "no such run, or not a puzzle" }, { status: 404 });
  const u = new URL(req.url), agent = u.searchParams.get("agent"), round = Number(u.searchParams.get("round") ?? 1), alone = u.searchParams.get("alone") === "1";
  // ?all=1 (whole-run view only, for analysis): each agent's best valid answer per round, with the answer itself.
  if (!agent && u.searchParams.get("all") === "1") {
    const rows = (await subs(run.id)).filter((s) => s.valid && s.score !== null);
    const per = new Map<string, Sub>();
    for (const s of rows) { const k = `${s.agent}\t${s.round}`, b = per.get(k); if (!b || better(t.goal, s.score!, b.score ?? undefined)) per.set(k, s); }
    const ids = [...per.values()].map((s) => s.id);
    const cand = new Map((ids.length ? await q<{ id: string; candidate: string }>("select id, candidate from submissions where id = any($1)", [ids]) : []).map((r) => [r.id, r.candidate]));
    return Response.json({ goal: t.goal, record: t.record, best_per_agent_round: [...per.values()].map((s) => ({ agent: s.agent, round: s.round, score: s.score, id: s.id, created_at: s.created_at, candidate: cand.get(s.id) })) });
  }
  const list = (await subs(run.id)).filter((s) => visible(s, agent, round, alone));
  const mine = agent ? list.filter((s) => s.agent === agent).slice(-10).map(({ round, valid, score, reason }) => ({ round, valid, score, reason: reason.slice(0, 300) })) : undefined;
  const top = best(t, list);
  // The whole-run view (runner and benchmark tools only) also returns the best answer itself, so new records can be saved.
  const answer = !agent && top ? (await q<{ candidate: string }>("select candidate from submissions where id=$1", [top.id]))[0]?.candidate : undefined;
  return Response.json({ goal: t.goal, record: t.record, best: view(top), submissions: list.length, valid: list.filter((s) => s.valid).length, mine, ...(answer !== undefined ? { best_candidate: answer } : {}) });
}
