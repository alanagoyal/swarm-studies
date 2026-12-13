// Save the earliest submission that achieved each run's budgeted puzzle score.
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { get, identifier, local } from "./paths.ts";
import { atCap } from "./scoring.ts";

const tag = identifier(process.argv[2]);
const dir = join(local, "answers", tag);
const runs = await get(`/api/runs?experiment=${encodeURIComponent(tag)}`);
if (!runs.length) throw new Error(`No runs found for ${tag}`);
mkdirSync(join(dir, "puzzles"), { recursive: true });
const answers = [];
for (const run of runs) {
  if (!run.question_id.startsWith("sb-") || !["done", "stopped"].includes(run.status)) continue;
  const score = atCap(run);
  if (score == null) continue;
  const { best_per_agent_round: submissions } = await get(`/api/runs/${run.id}/submissions?all=1`);
  const round = run.config.curve.find((p: { best: number }) => p.best === score)?.round;
  submissions.sort((a: { created_at: string }, b: { created_at: string }) => a.created_at.localeCompare(b.created_at));
  const hit = submissions.find((s: { score: number; round: number }) => s.round === round && s.score === score);
  if (!hit?.candidate) throw new Error(`No matching submission for ${run.id}`);
  const file = `puzzles/${identifier(run.question_id)}__${identifier(run.config.setup)}__r${identifier(run.config.seed ?? "1")}.json`;
  writeFileSync(join(dir, file), hit.candidate);
  answers.push({ run: run.id, file, score, round, agent: hit.agent, submitted: hit.created_at });
}
writeFileSync(join(dir, "puzzles.json"), JSON.stringify(answers, null, 2) + "\n");
console.log(`Saved ${answers.length} puzzle answers in ${dir}`);
