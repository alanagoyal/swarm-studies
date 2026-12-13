import { z } from "zod";
import { authorized, deny } from "../../../../../lib/auth.ts";
import { board, getRun } from "../../../../../lib/data.ts";
import { q } from "../../../../../lib/db.ts";
const Body = z.object({
  report: z.object({
    headline: z.string().min(1).max(300), story: z.string().min(1).max(2000), still_open: z.string().min(1).max(1200),
    findings: z.array(z.object({ title: z.string().min(1).max(160), plain: z.string().min(1).max(900), kind: z.enum(["proved", "computed", "cited", "ruled_out"]), posts: z.array(z.string()).min(1).max(8) }).strict()).max(8),
  }).strict(),
  takeaways: z.array(z.object({ id: z.string(), text: z.string().min(1).max(600) }).strict()).max(200),
}).strict();
/** Plain-language report. Cannot change any check result, and never overwrites a takeaway an agent wrote itself. */
export async function POST(req: Request, { params }: { params: Promise<{ id: string }> }) {
  if (!authorized(req)) return deny();
  const b = Body.safeParse(await req.json().catch(() => null));
  if (!b.success) return Response.json({ error: z.prettifyError(b.error) }, { status: 400 });
  const run = await getRun((await params).id);
  if (!run) return Response.json({ error: "not found" }, { status: 404 });
  const known = new Set((await board(run.id)).map((c) => c.id));
  const bad = [...b.data.report.findings.flatMap((f) => f.posts), ...b.data.takeaways.map((t) => t.id)].filter((x) => !known.has(x));
  if (bad.length) return Response.json({ error: `unknown posts: ${bad.join(", ")}` }, { status: 400 });
  await q("update runs set report=$2::jsonb where id=$1", [run.id, JSON.stringify(b.data.report)]);
  for (const t of b.data.takeaways) await q("update contributions set takeaway=$2 where id=$1 and run_id=$3 and takeaway is null", [t.id, t.text, run.id]);
  return Response.json({ ok: true });
}
