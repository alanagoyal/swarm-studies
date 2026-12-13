import { z } from "zod";
import { authorized, deny } from "../../../../../lib/auth.ts";
import { board, getQuestion, getRun, newId } from "../../../../../lib/data.ts";
import { q } from "../../../../../lib/db.ts";
import { checkLean, runPython } from "../../../../../lib/sandbox.ts";
import { KINDS } from "../../../../../lib/types.ts";
export const maxDuration = 800;
const Body = z.object({
  round: z.number().int().min(1).max(1000), agent: z.string().max(60), role: z.string().max(40), kind: z.enum(KINDS),
  title: z.string().min(1).max(200), takeaway: z.string().min(1).max(600).optional(), body: z.string().min(1).max(40_000), builds_on: z.array(z.string()).max(20).default([]), objects_to: z.string().optional(),
  code_kind: z.enum(["python", "lean"]).optional(), code: z.string().max(200_000).optional(),
}).strict().refine((b) => !!b.code === !!b.code_kind, "code and code_kind go together")
  .refine((b) => (b.kind === "objection") === !!b.objects_to, "objections, and only objections, need objects_to");
export async function POST(req: Request, { params }: { params: Promise<{ id: string }> }) {
  if (!authorized(req)) return deny();
  const b = Body.safeParse(await req.json().catch(() => null));
  if (!b.success) return Response.json({ error: z.prettifyError(b.error) }, { status: 400 });
  const run = await getRun((await params).id);
  if (!run) return Response.json({ error: "no such run" }, { status: 404 });
  if (run.status !== "running") return Response.json({ error: `run is ${run.status}` }, { status: 409 });
  const d = b.data, known = new Set((await board(run.id)).map((c) => c.id));
  const missing = [...d.builds_on, ...(d.objects_to ? [d.objects_to] : [])].filter((x) => !known.has(x));
  if (missing.length) return Response.json({ error: `unknown contribution ids: ${missing.join(", ")}` }, { status: 400 });
  const id = newId("c");
  await q(`insert into contributions(id,run_id,question_id,round,agent,role,kind,title,body,builds_on,objects_to,code_kind,code,takeaway) values ($1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13,$14)`,
    [id, run.id, run.question_id, d.round, d.agent, d.role, d.kind, d.title, d.body, d.builds_on, d.objects_to ?? null, d.code_kind ?? null, d.code ?? null, d.takeaway ?? null]);
  // The server runs the check itself: an agent cannot award its own badge.
  let check = null;
  if (d.code && d.code_kind) {
    check = d.code_kind === "python" ? await runPython(d.code) : await checkLean(d.code, (await getQuestion(run.question_id))!);
    await q("insert into checks(id,contribution_id,method,status,output) values ($1,$2,$3,$4,$5)", [newId("k"), id, d.code_kind, check.status, check.output]);
  }
  return Response.json({ id, check }, { status: 201 });
}
