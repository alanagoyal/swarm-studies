// Answers submitted to puzzle checkers, and who may see which.
import { better, type Task } from "./bench.ts";
import { q } from "./db.ts";

export type Sub = { id: string; round: number; agent: string; valid: boolean; score: number | null; reason: string; created_at: string };

/** Same rule as the board: round 1 is independent, and "alone" agents only ever see their own work. */
export const visible = (s: Sub, agent: string | null, round: number, alone: boolean) => agent === null || s.agent === agent || (round > 1 && !alone);
export const subs = (runId: string) => q<Sub>("select id, round, agent, valid, score, reason, created_at from submissions where run_id=$1 order by created_at, id", [runId]);
export function best(t: Task, list: Sub[]) {
  let b: Sub | undefined;
  for (const s of list) if (s.valid && s.score !== null && better(t.goal, s.score, b?.score)) b = s;
  return b;
}
export const view = (s?: Sub) => s ? { id: s.id, score: s.score, agent: s.agent, round: s.round } : null;
/** The best candidate an agent may see, as JSON text, for /tmp/best.json. */
export async function bestCandidate(runId: string, t: Task, agent: string, round: number, alone: boolean) {
  const b = best(t, (await subs(runId)).filter((s) => visible(s, agent, round, alone)));
  return b ? (await q<{ candidate: string }>("select candidate from submissions where id=$1", [b.id]))[0].candidate : "null";
}
