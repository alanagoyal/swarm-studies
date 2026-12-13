// Offline integrity check. Re-run the puzzle checkers and trace each recorded
// proof to its file and budget. Replaying Lean itself is a separate step.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { leanResult } from "./lean.ts";
import { atCap, gapClosed } from "./scoring.ts";

const read = (file: string) => readFileSync(join(import.meta.dirname, file), "utf8");
const json = (file: string) => JSON.parse(read(file));
const figures = JSON.parse(read("results/site-data.js").split("window.SB = ")[1].trim().slice(0, -1));
const setups = ["solo-codex", "solo-claude", "solo-gemini", "swarm", "leaderless-mixed", "independent", "best-of-mixed"];
const problems: string[] = json("studies/study1.json").problems;

for (const tag of ["study1", "codex63"]) {
  const { runs, rows } = json(`results/${tag}.json`);
  const answers = json(`answers/${tag}/puzzles.json`);
  const { proofs } = json(`results/proof-audit-${tag}.json`);
  const expected = tag === "study1" ? setups : ["solo-codex-6.3"];
  assert.equal(runs.length, problems.length * expected.length);
  assert.equal(answers.length, runs.length / 2);
  for (const p of proofs) {
    const file = read(`answers/${tag}/proofs/${p.contribution}.lean`);
    assert.equal(createHash("sha256").update(file.trim()).digest("hex").slice(0, 12), p.sha256);
    assert.ok(p.verdict_ok && p.has_result && !p.flags.length, p.contribution);
  }
  for (const problem of problems) for (const setup of expected) {
    const run = runs.find((r: any) => r.question_id === problem && r.config.setup === setup);
    assert.ok(run, `Missing ${problem} / ${setup}`);
    const row = rows.find((r: any) => r.problem === problem && r.setup === setup);
    const figure = figures.runs.find((r: any) => r.id === run.id);
    if (tag === "study1") assert.ok(figure, run.id);
    if (problem.startsWith("sb-")) {
      const answer = answers.find((a: any) => a.run === run.id);
      const dir = "../problems/" + problem.slice(3);
      const result = JSON.parse(execFileSync("python3", ["-I", dir + "/check.py", `answers/${tag}/${answer.file}`],
        { cwd: import.meta.dirname, encoding: "utf8", timeout: 60000 }));
      assert.ok(result.valid, answer.file);
      assert.equal(result.score, answer.score);
      assert.equal(answer.score, atCap(run));
      const baseline = Number(json(dir + "/baseline/score.json").score);
      const gap = gapClosed(result.score, baseline, json(dir + "/record.json").record);
      assert.equal(gap, row.values[0], run.id);
      if (figure) assert.equal(figure.gap, gap);
    } else {
      const board = proofs.filter((p: any) => p.run === run.id)
        .map((p: any) => ({ code_kind: "lean", check_status: "passed", round: p.round }));
      const proof = leanResult(run, board, tag);
      assert.deepEqual(proof, run.lean ?? null, run.id);
      assert.equal(!!proof?.withinBudget, run.solved);
      if (figure) assert.equal(figure.toBest, proof?.tokens ?? null);
    }
  }
  const table = execFileSync(process.execPath, ["table.ts", tag, "--archive"], { cwd: import.meta.dirname, encoding: "utf8" });
  assert.ok(table === read(`results/${tag}.md`), `${tag} table differs from the saved results`);
  console.log(`${tag}: ${runs.length} runs, ${answers.length} puzzle answers, and ${proofs.length} proof files verified (hashes only for Lean).`);
}
