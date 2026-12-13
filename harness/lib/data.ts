import { randomUUID } from "node:crypto";
import { q } from "./db.ts";
import type { Contribution, Question, Run } from "./types.ts";

export const newId = (p: string) => `${p}_${randomUUID().replace(/-/g, "").slice(0, 12)}`;

export async function listQuestions(f: { source?: string; status?: string; search?: string; page?: number }) {
  const page = Math.max(1, f.page ?? 1);
  const where = `($1::text is null or source=$1) and ($2::text is null or status=$2) and ($3::text is null or title ilike $3 or statement ilike $3 or plain_title ilike $3 or plain ilike $3 or id ilike $3)`;
  const params = [f.source || null, f.status || null, f.search ? `%${f.search.replace(/[%_\\]/g, "\\$&")}%` : null];
  const rows = await q<Question & { runs: number }>(
    `select id, source, title, statement, plain_title, plain, why, source_url, tags, status, upstream_status, lean_theorem, lean_kind, (select count(*)::int from runs r where r.question_id=questions.id and r.config->>'smoke' is distinct from 'true') as runs
     from questions where ${where} order by runs desc, (plain_title is null), source, length(id), id limit 50 offset ${(page - 1) * 50}`, params);
  const [{ n }] = await q<{ n: number }>(`select count(*)::int n from questions where ${where}`, params);
  return { rows, total: n, page };
}
export const getQuestion = async (id: string) => (await q<Question>("select * from questions where id=$1", [id]))[0];
export const getRun = async (id: string) => (await q<Run>("select * from runs where id=$1", [id]))[0];
export const recentRuns = () => q<Run>(
  "select * from runs where config->>'smoke' is distinct from 'true' order by started_at desc limit 50"
);
export const board = (runId: string) => q<Contribution>(
  `select c.*, k.status check_status, k.output check_output,
     (select count(*)::int from contributions o where o.objects_to=c.id) objections
   from contributions c left join lateral (select status, output from checks where contribution_id=c.id order by created_at desc limit 1) k on true
   where c.run_id=$1 order by c.created_at, c.id`, [runId]);
