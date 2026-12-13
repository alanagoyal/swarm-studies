import { z } from "zod";
import { authorized, deny } from "../../../../lib/auth.ts";
import { board, getRun } from "../../../../lib/data.ts";
import { q } from "../../../../lib/db.ts";
type P = { params: Promise<{ id: string }> };
export async function GET(_: Request, { params }: P) {
  const run = await getRun((await params).id);
  return run ? Response.json({ ...run, board: await board(run.id) }) : Response.json({ error: "not found" }, { status: 404 });
}
const Body = z.object({
  status: z.enum(["running", "done", "stopped", "failed"]).optional(), round: z.number().int().min(0).max(1000).optional(),
  stop_reason: z.string().max(500).optional(), summary: z.string().max(20_000).optional(), follow_ups: z.array(z.string().max(1000)).max(20).optional(),
  tokens: z.number().int().min(0).optional(),
  // Merged into the run's config, e.g. tokens per engine or rate-limit waits. Keys given replace keys stored.
  config: z.record(z.string(), z.unknown()).optional(),
}).strict();
export async function PATCH(req: Request, { params }: P) {
  if (!authorized(req)) return deny();
  const b = Body.safeParse(await req.json().catch(() => null));
  if (!b.success) return Response.json({ error: z.prettifyError(b.error) }, { status: 400 });
  const d = b.data;
  const rows = await q(
    `update runs set status=coalesce($2,status), round=coalesce($3,round), stop_reason=coalesce($4,stop_reason), summary=coalesce($5,summary),
     follow_ups=coalesce($6::jsonb,follow_ups), tokens=coalesce($7,tokens), config=config || coalesce($8::jsonb,'{}'::jsonb), ended_at=case when $2 in ('done','stopped','failed') then now() else ended_at end where id=$1 returning id`,
    [(await params).id, d.status ?? null, d.round ?? null, d.stop_reason ?? null, d.summary ?? null, d.follow_ups ? JSON.stringify(d.follow_ups) : null, d.tokens ?? null, d.config ? JSON.stringify(d.config) : null]);
  return rows.length ? Response.json({ ok: true }) : Response.json({ error: "not found" }, { status: 404 });
}
