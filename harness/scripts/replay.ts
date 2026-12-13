// Replay one archived passing proof with the native judge.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import type { Question } from "../lib/types.ts";

const [tag, id] = process.argv.slice(2);
if (!["study1", "codex63"].includes(tag) || !/^c_[0-9a-f]+$/.test(id)) {
  throw new Error("usage: node scripts/replay.ts study1|codex63 <contribution-id>");
}
const audit = JSON.parse(readFileSync(`../bench/results/proof-audit-${tag}.json`, "utf8"));
const proof = audit.proofs.find((p: { contribution: string }) => p.contribution === id);
if (!proof) throw new Error(`Unknown proof ${id} in ${tag}`);
const questions: Question[] = JSON.parse(readFileSync("data/questions.json", "utf8"));
const question = questions.find(q => q.id === proof.problem);
if (!question) throw new Error(`Unknown question ${proof.problem}`);
const source = readFileSync(join("../bench/answers", tag, "proofs", id + ".lean"), "utf8");
process.env.SANDBOX = "local";
const { checkLean } = await import("../lib/sandbox.ts");
const check = await checkLean(source, question);
console.log(check.output);
if (check.status !== "passed") process.exitCode = 1;
