import { z } from "zod";
import { authorized, deny } from "../../../lib/auth.ts";
import { getQuestion, newId } from "../../../lib/data.ts";
import { task } from "../../../lib/bench.ts";
import { q } from "../../../lib/db.ts";
import { best, subs } from "../../../lib/submissions.ts";
const Body = z.object({ question_id: z.string().max(200), config: z.record(z.string(), z.unknown()) });
export async function POST(req: Request) {
  if (!authorized(req)) return deny();
  const b = Body.safeParse(await req.json().catch(() => null));
  if (!b.success) return Response.json({ error: z.prettifyError(b.error) }, { status: 400 });
  if (!(await getQuestion(b.data.question_id))) return Response.json({ error: "no such question" }, { status: 404 });
  const id = newId("run");
  await q("insert into runs(id, question_id, config) values ($1,$2,$3::jsonb)", [id, b.data.question_id, JSON.stringify(b.data.config)]);
  return Response.json({ id }, { status: 201 });
}

/** Experiment runs with their outcome, for the results table: GET /api/runs?experiment=<tag> */
export async function GET(req: Request) {
  if (!authorized(req)) return deny();
  const tag = new URL(req.url).searchParams.get("experiment");
  if (!tag) return Response.json({ error: "experiment is required" }, { status: 400 });
  const runs = await q<{ id: string; question_id: string; status: string; round: number; config: any; tokens: number; stop_reason: string | null; started_at: string; ended_at: string | null; solved: boolean }>(
    `select r.id, r.question_id, r.status, r.round, r.config, r.tokens, r.stop_reason, r.started_at, r.ended_at,
       exists (select 1 from contributions c where c.run_id=r.id and c.code_kind='lean'
         and (select status from checks k where k.contribution_id=c.id order by created_at desc limit 1)='passed') solved
     from runs r where r.config->>'experiment'=$1 order by r.started_at`, [tag]);
  return Response.json(await Promise.all(runs.map(async (r) => {
    const t = task(r.question_id);
    if (!t) return r;
    const b = best(t, await subs(r.id));
    return { ...r, solved: undefined, goal: t.goal, record: t.record, best: b?.score ?? null, best_agent: b?.agent ?? null, best_round: b?.round ?? null };
  })));
}
