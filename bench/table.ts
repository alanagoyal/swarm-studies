// node bench/table.ts <experiment-tag>
// The results table: every setup's outcome on every problem, from the runs stored in the harness.
// Puzzles: "gap closed" = share of the gap between our naive baseline and the record that the run's best valid answer closed
// (0 = no better than naive, 1 = matched the record, >1 = new record; a run with no valid answer counts as 0).
// Lean problems: solved or not. Writes bench/local/results/<tag>.md and .json.
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { leanResult } from "./lean.ts";
import { get, identifier, results, root } from "./paths.ts";
import { atCap, gapClosed } from "./scoring.ts";

const tag = identifier(process.argv[2]);
const archived = process.argv[3] === "--archive";
const snapshot = join(root, "bench/results", tag + ".json");
const runs: any[] = archived ? JSON.parse(readFileSync(snapshot, "utf8")).runs
  : await get(`/api/runs?experiment=${encodeURIComponent(tag)}`);
if (!runs.length) throw new Error(`No runs found for ${tag}`);
// Lean: solved only if the passing proof's round ended within the cap; tokens to solve = tokens at the end of that round.
if (!archived) for (const run of runs.filter((x) => !String(x.question_id).startsWith("sb-") && x.solved)) {
  const { board } = await get(`/api/runs/${run.id}`);
  run.lean = leanResult(run, board, tag);
  run.solvedOverBudget = !!run.lean && !run.lean.withinBudget;
  run.solved = !!run.lean?.withinBudget;
}

const baseline = (qid: string) => {
  const f = join(root, "problems", qid.slice(3), "baseline", "score.json");
  return existsSync(f) ? Number(JSON.parse(readFileSync(f, "utf8")).score) : NaN;
};
const gap = (run: any) => gapClosed(atCap(run), baseline(run.question_id), run.record);
// Speed: tokens spent until the run first reached its scored answer (puzzles: the first round whose best equals the
// at-cap best; Lean: tokens at the end of the round the passing proof was posted, within the cap). null = never got there.
const toBest = (run: any, bench: boolean) => {
  if (!bench) return run.solved ? run.lean.tokens : null;
  const best = atCap(run), cap = run.config?.maxTokens ?? Infinity, curve: any[] = run.config?.curve ?? [];
  if (best == null) return null;
  return curve.find((p) => p.best === best && p.tokens <= cap)?.tokens ?? curve.find((p) => p.best === best)?.tokens ?? null;
};
const minutes = (run: any) => run.ended_at ? (new Date(run.ended_at).getTime() - new Date(run.started_at).getTime()) / 60_000 : NaN;
const mean = (xs: number[]) => (xs = xs.filter(Number.isFinite)).length ? xs.reduce((a, b) => a + b, 0) / xs.length : NaN;
const k = (x: number) => Number.isFinite(x) ? x.toLocaleString("en-US") : "–";
const f = (x: number, d = 2) => Number.isFinite(x) ? x.toFixed(d) : "–";

type Row = { problem: string; setup: string; runs: number; unfinished: number; score: string; best: string; tokens: number; minutes: number; values: number[]; speed: number[] };
const groups = new Map<string, any[]>();
for (const run of runs) {
  const k = `${run.question_id}\t${run.config?.setup ?? run.config?.arm ?? "?"}`;
  groups.set(k, [...(groups.get(k) ?? []), run]);
}
const rows: Row[] = [...groups].map(([k, rs]) => {
  const [problem, setup] = k.split("\t"), done = rs.filter((x) => x.status === "done" || x.status === "stopped"), bench = problem.startsWith("sb-");
  const values = done.map((x) => bench ? gap(x) : x.solved ? 1 : 0);
  const speed = done.map((x) => toBest(x, bench)).filter((t): t is number => t != null);
  return { problem, setup, runs: done.length, unfinished: rs.length - done.length, values, speed,
    score: bench ? f(mean(values)) : `${values.filter(Boolean).length}/${values.length} solved${done.some((x) => x.solvedOverBudget) ? ` (+${done.filter((x) => x.solvedOverBudget).length} over budget)` : ""}`,
    best: bench ? done.map((x) => atCap(x) ?? "none").join(", ") : "",
    tokens: Math.round(mean(done.map((x) => x.tokens))), minutes: Math.round(mean(done.map(minutes))) };
}).sort((a, b) => a.problem.localeCompare(b.problem) || a.setup.localeCompare(b.setup));

// Overall per setup: mean gap closed over puzzles, share of Lean problems solved.
const setups = [...new Set(rows.map((x) => x.setup))].sort();
const overall = setups.map((s) => {
  const mine = rows.filter((x) => x.setup === s);
  return { setup: s, gap: mean(mine.filter((x) => x.problem.startsWith("sb-")).flatMap((x) => x.values)),
    solved: mean(mine.filter((x) => !x.problem.startsWith("sb-")).flatMap((x) => x.values)),
    puzzleSpeed: Math.round(mean(mine.filter((x) => x.problem.startsWith("sb-")).flatMap((x) => x.speed))),
    leanSpeed: Math.round(mean(mine.filter((x) => !x.problem.startsWith("sb-")).flatMap((x) => x.speed))), tokens: Math.round(mean(mine.map((x) => x.tokens))), runs: mine.reduce((a, x) => a + x.runs, 0) };
});

const md = [`# ${tag}`, "", `${runs.length} run${runs.length === 1 ? "" : "s"}. Gap closed: 0 = naive baseline, 1 = matched the record, above 1 = new record. Scored at the token cap (last round finished within it).`, "",
  "Speed = mean tokens spent until the run first reached its scored answer (puzzles) or its passing proof (Lean); runs that never got there are left out.", "",
  "| Setup | Runs | Puzzles: mean gap closed | Puzzles: tokens to best | Lean: share solved | Lean: tokens to solve | Mean tokens per run |", "|---|---|---|---|---|---|---|",
  ...overall.map((o) => `| ${o.setup} | ${o.runs} | ${f(o.gap)} | ${k(o.puzzleSpeed)} | ${Number.isFinite(o.solved) ? `${Math.round(o.solved * 100)}%` : "–"} | ${k(o.leanSpeed)} | ${k(o.tokens)} |`), "",
  "| Problem | Setup | Runs | Score | Best per run | Tokens to best | Mean tokens | Mean minutes |", "|---|---|---|---|---|---|---|---|",
  ...rows.map((x) => `| ${x.problem} | ${x.setup} | ${x.runs}${x.unfinished ? ` (+${x.unfinished} incomplete)` : ""} | ${x.score} | ${x.best} | ${k(Math.round(mean(x.speed)))} | ${k(x.tokens)} | ${x.minutes} |`), ""].join("\n");
if (!archived) {
  mkdirSync(results, { recursive: true });
  writeFileSync(join(results, `${tag}.md`), md);
  writeFileSync(join(results, `${tag}.json`), JSON.stringify({ tag, overall, rows, runs }, null, 1));
}
process.stdout.write(md);
