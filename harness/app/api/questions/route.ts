import { listQuestions } from "../../../lib/data.ts";
export async function GET(req: Request) {
  const p = new URL(req.url).searchParams;
  return Response.json(await listQuestions({ source: p.get("source") ?? "", status: p.get("status") ?? "", search: p.get("q") ?? "", page: Number(p.get("page")) || 1 }));
}
