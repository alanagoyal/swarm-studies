import { getQuestion } from "../../../../lib/data.ts";
export async function GET(_: Request, { params }: { params: Promise<{ id: string }> }) {
  const q = await getQuestion((await params).id);
  return q ? Response.json(q) : Response.json({ error: "not found" }, { status: 404 });
}
