import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { blind, SOLO, turnPrompt } from "../swarm/roles.ts";
import { better } from "../lib/bench.ts";
import type { Question } from "../lib/types.ts";
import { atCap, gapClosed } from "../../bench/scoring.ts";
import { leanResult } from "../../bench/lean.ts";

test("score at the last completed round within budget, including exact equality", () => {
  const curve = [{ tokens: 10, best: null }, { tokens: 20, best: 5 }, { tokens: 30, best: 6 }];
  assert.equal(atCap({ config: { curve, maxTokens: 20 } }), 5);
  assert.equal(atCap({ config: { curve, maxTokens: 19 } }), null);
  assert.equal(gapClosed(5, 2, 6), .75);
  assert.equal(gapClosed(5, 8, 4), .75);
  assert.equal(gapClosed(7, 2, 6), 1.25);
  assert.equal(gapClosed(null, 2, 6), 0);
  assert.ok(better("min", 4, 5));
  assert.ok(!better("max", 4, 5));
});

test("proof scoring uses the first passing round, even if the runner kept working", () => {
  const run = { config: { maxTokens: 100, curve: [{ round: 1, tokens: 90 }, { round: 2, tokens: 110 }] } };
  const passed = { code_kind: "lean", check_status: "passed", round: 2 };
  assert.equal(leanResult(run, [{ ...passed, check_status: "lemma" }], "test"), null);
  assert.equal(leanResult(run, [passed], "test")?.withinBudget, false);
  assert.equal(leanResult(run, [passed, { ...passed, round: 1 }], "test")?.tokens, 90);
});

test("old logs include usage before a plan-limit retry", () => {
  const run = { id: "run_65ec3c328fe0", config: { maxTokens: 1000000 } };
  const board = [{ code_kind: "lean", check_status: "passed", round: 2 }];
  assert.equal(leanResult(run, board, "study1")?.tokens, 811938);
});

test("blind prompts for all eight proof problems hide published proofs", () => {
  const questions: Question[] = JSON.parse(readFileSync("data/questions.json", "utf8"));
  const study = JSON.parse(readFileSync("../bench/studies/study1.json", "utf8"));
  const lean = questions.filter(q => study.problems.includes(q.id));
  assert.equal(lean.length, 8);
  for (const q of lean) {
    const prompt = turnPrompt(blind(q), SOLO("codex"), 1);
    assert.doesNotMatch(prompt, /formal_proof using|category research solved|https?:\/\//, q.id);
    assert.ok(q.lean_theorem && prompt.includes(q.lean_theorem), q.id);
  }
});
