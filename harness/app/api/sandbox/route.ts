import { z } from "zod";
import { authorized, deny } from "../../../lib/auth.ts";
import { task } from "../../../lib/bench.ts";
import { getQuestion } from "../../../lib/data.ts";
import { checkLean, runPython } from "../../../lib/sandbox.ts";
import { bestCandidate } from "../../../lib/submissions.ts";
export const maxDuration = 800;
const Body = z.object({ kind: z.enum(["python", "lean"]), code: z.string().min(1).max(200_000), question_id: z.string(),
  // puzzles: who is asking, so the sandbox can hold the best answer that agent may see as /tmp/best.json.
  run_id: z.string().max(100).optional(), agent: z.string().max(100).optional(), round: z.number().int().min(1).max(1000).optional(), alone: z.boolean().optional() }).strict();
/** Scratch runs for agents. Nothing is stored and no badge is awarded. */
export async function POST(req: Request) {
  if (!authorized(req)) return deny();
  const b = Body.safeParse(await req.json().catch(() => null));
  if (!b.success) return Response.json({ error: z.prettifyError(b.error) }, { status: 400 });
  const d = b.data, t = task(d.question_id);
  if (d.kind === "python") {
    const files: Record<string, string> = t && d.run_id && d.agent ? { "/tmp/best.json": await bestCandidate(d.run_id, t, d.agent, d.round ?? 1, !!d.alone) } : {};
    const { stdout, ...r } = await runPython(d.code, req.signal, 120_000, files);
    return Response.json(r);
  }
  const q = await getQuestion(d.question_id);
  return q ? Response.json(await checkLean(d.code, q, req.signal)) : Response.json({ error: "not found" }, { status: 404 });
}
