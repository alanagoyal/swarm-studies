// Construction problems: tasks and checkers live in $SWARMBENCH_DIR/<slug>/ (task.json, check.py).
// Their question ids are "sb-<slug>". The checker is ours: agents see only its verdict, never its code.
import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { Question } from "./types.ts";

export type Task = { title: string; goal: "max" | "min"; record: number; statement: string; format: string; score: string; tags: string[] };
export type Verdict = { valid: boolean; score: number | null; reason: string };
const DIR = process.env.SWARMBENCH_DIR ?? join(process.cwd(), "..", "problems"); // the repo's problems/ when the server runs from harness/
export const isBench = (qid: string) => qid.startsWith("sb-");
const slugOf = (qid: string) => qid.slice(3);

export function task(qid: string): Task | undefined {
  if (!DIR || !isBench(qid) || !/^[a-z0-9-]+$/.test(slugOf(qid))) return;
  const f = join(DIR, slugOf(qid), "task.json");
  return existsSync(f) ? JSON.parse(readFileSync(f, "utf8")) : undefined;
}
/** Bigger is better for "max" problems, smaller for "min". */
export const better = (goal: Task["goal"], a: number, b: number | null | undefined) => b == null || (goal === "max" ? a > b : a < b);

/** Everything an agent is told about the problem. Where the record comes from is left out on purpose. */
export const statement = (t: Task) => `${t.statement}

ANSWER FORMAT (JSON): ${t.format}

SCORE: ${t.score} Best known result: ${t.record}. Matching it is a strong result; beating it would be new.`;

export function benchQuestions(): Question[] {
  // The puzzle directory lives outside the Next.js project and is read at runtime.
  if (!DIR || !existsSync(/* turbopackIgnore: true */ DIR)) return [];
  return readdirSync(/* turbopackIgnore: true */ DIR).filter((d) => existsSync(join(DIR, d, "task.json")) && existsSync(join(DIR, d, "check.py"))).map((d) => {
    const t = task(`sb-${d}`)!;
    return { id: `sb-${d}`, source: "swarmbench", title: t.title, statement: statement(t), source_url: "hidden for this test", refs: [], tags: t.tags,
      status: "open", upstream_status: null, lean_module: null, lean_theorem: null, lean_source: null, lean_kind: null, license: "See the puzzle’s record.json", upstream_rev: "local" };
  });
}

/** Runs our checker on a candidate (JSON text). The candidate is data only; the checker rejects malformed input itself. */
export function check(qid: string, candidate: string): Promise<Verdict> {
  if (!task(qid)) return Promise.resolve({ valid: false, score: null, reason: "no checker for this problem" });
  if (candidate.length > 5_000_000) return Promise.resolve({ valid: false, score: null, reason: "candidate over 5 MB" });
  const dir = mkdtempSync(join(tmpdir(), "sb-")), file = join(dir, `${randomUUID()}.json`);
  writeFileSync(file, candidate);
  return new Promise((resolve) => {
    const p = spawn("python3", ["-I", join(DIR!, slugOf(qid), "check.py"), file], { stdio: ["ignore", "pipe", "pipe"] });
    let out = "", err = "";
    const t = setTimeout(() => p.kill("SIGKILL"), 60_000);
    p.stdout.on("data", (d) => (out += d)); p.stderr.on("data", (d) => (err += d));
    p.on("error", (error) => { err += error.message; });
    p.on("close", () => {
      clearTimeout(t); rmSync(dir, { recursive: true, force: true });
      try {
        const v = JSON.parse(out.trim().split("\n").pop()!);
        resolve({ valid: v.valid === true && typeof v.score === "number", score: typeof v.score === "number" ? v.score : null, reason: String(v.reason ?? "").slice(0, 1000) });
      } catch { resolve({ valid: false, score: null, reason: `checker error: ${(err || out).slice(-300)}` }); }
    });
  });
}
