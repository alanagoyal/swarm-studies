import { authorized, deny } from "../../../../../lib/auth.ts";
import { getQuestion, newId } from "../../../../../lib/data.ts";
import { q } from "../../../../../lib/db.ts";
import { checkLean, runPython } from "../../../../../lib/sandbox.ts";
import type { Contribution } from "../../../../../lib/types.ts";
export const maxDuration = 800;
/** Re-run the check on the code already stored. The caller cannot supply code or a result. */
export async function POST(req: Request, { params }: { params: Promise<{ id: string }> }) {
  if (!authorized(req)) return deny();
  const c = (await q<Contribution>("select * from contributions where id=$1", [(await params).id]))[0];
  if (!c?.code) return Response.json({ error: "no stored code" }, { status: 404 });
  const r = c.code_kind === "python" ? await runPython(c.code) : await checkLean(c.code, (await getQuestion(c.question_id))!);
  await q("insert into checks(id,contribution_id,method,status,output) values ($1,$2,$3,$4,$5)", [newId("k"), c.id, c.code_kind, r.status, r.output]);
  return Response.json(r);
}
