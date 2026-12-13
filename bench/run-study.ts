// node bench/run-study.ts bench/studies/<study>.json [--tag <new-tag>] [--dry-run]
import { spawn } from "node:child_process";
import { existsSync, mkdirSync, openSync, closeSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { parseArgs } from "node:util";
import { get, harness, identifier, local } from "./paths.ts";

type Study = { tag: string; problems: string[]; setups: Record<string, string[]>; repeats: number; parallel: number; common: string[] };
const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: { tag: { type: "string" }, "dry-run": { type: "boolean" } },
});
if (positionals.length !== 1) throw new Error("usage: node bench/run-study.ts <study.json> [--tag <name>] [--dry-run]");
const study: Study = JSON.parse(readFileSync(positionals[0], "utf8"));
const tag = identifier(values.tag ?? study.tag);
const logs = join(local, "logs", tag);
if (![study.parallel, study.repeats].every((n) => Number.isSafeInteger(n) && n > 0)) {
  throw new Error("parallel and repeats must be positive integers");
}
if (!study.problems.length || !Object.keys(study.setups).length || new Set(study.problems).size !== study.problems.length) {
  throw new Error("Provide distinct problems and at least one setup");
}

type Job = { name: string; file: string; args: string[] };
const jobs: Job[] = [];
for (let r = 1; r <= study.repeats; r++) {
  for (const problem of study.problems) {
    for (const [setup, args] of Object.entries(study.setups)) {
      const name = `${identifier(problem)}__${identifier(setup)}__r${r}`;
      jobs.push({ name, file: join(logs, name + ".log"), args: [
        problem, ...study.common, ...args, "--experiment", tag, "--setup", setup, "--seed", String(r),
      ] });
    }
  }
}
const todo = jobs.filter(({ file }) => !existsSync(file) || !/^(done|stopped): /m.test(readFileSync(file, "utf8")));
console.log(`${tag}: ${jobs.length} jobs, ${jobs.length - todo.length} already finished, ${study.parallel} at a time`);
if (values["dry-run"]) {
  for (const job of todo) console.log(job.name, ...job.args);
  process.exit(0);
}
if (!todo.length) process.exit(0);

// A second copy of a job in the database would count twice in the table.
const existing = await get(`/api/runs?experiment=${encodeURIComponent(tag)}`);
const known = new Set(existing.map((r: any) => `${r.question_id}__${r.config.setup}__r${r.config.seed}`));
if (todo.some((job) => known.has(job.name))) {
  throw new Error(`The database already contains jobs without completed logs for ${tag}. Inspect them or use --tag with a fresh name.`);
}
mkdirSync(logs, { recursive: true });
async function run(job: Job) {
  console.log(`start ${job.name} → ${job.file}`);
  const fd = openSync(job.file, "w");
  try {
    const child = spawn(process.execPath, ["swarm/run.ts", ...job.args], { cwd: harness, stdio: ["ignore", fd, fd] });
    const code = await new Promise((resolve, reject) => child.on("error", reject).on("close", resolve));
    const status = readFileSync(job.file, "utf8").match(/^(done|stopped|failed): .*$/m)?.[0];
    console.log(`end ${job.name}: ${status?.slice(0, 160) ?? "exit " + code}`);
    if (code !== 0 || !status || status.startsWith("failed:")) process.exitCode = 1;
  } finally {
    closeSync(fd);
  }
}
let next = 0;
await Promise.all(Array.from({ length: Math.min(study.parallel, todo.length) }, async () => {
  while (!process.exitCode && next < todo.length) await run(todo[next++]);
}));
console.log(process.exitCode ? "Study stopped after a failure. Inspect the logs above." : `Finished ${tag}`);
