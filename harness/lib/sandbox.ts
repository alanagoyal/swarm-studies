import { SandboxClient } from "@basetenlabs/sandbox";
import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import type { Question } from "./types.ts";

export type CheckResult = { status: "passed" | "lemma" | "failed" | "error" | "unavailable"; output: string; stdout?: string };
const clip = (s: string, n = 12_000) => (s.length > n ? s.slice(0, n / 2) + "\n…[clipped]…\n" + s.slice(-n / 2) : s);
const PY_IMAGE = "oq-python:latest", LEAN_IMAGE = "oq-lean:latest";
// Baseten's own egress controls return NOT_IMPLEMENTED today, so agent code runs in an empty network
// namespace, as an unprivileged user. If that cannot be set up the command fails: there is no fallback.
const isolated = (cmd: string) => `unshare --net -- su nobody -s /bin/sh -c "cd /tmp && exec env -i PATH=/usr/local/bin:/usr/bin:/bin HOME=/tmp ${cmd}"`;

// The account's total sandbox memory is capped (4096 MB today), so checks wait their turn.
const CAP = Number(process.env.BASETEN_MEMORY_MB) || 4096;
const gate = ((globalThis as any).__oqgate ??= { used: 0, waiting: [] }) as { used: number; waiting: { mb: number; go: () => void }[] };
const pump = () => { while (gate.waiting.length && gate.used + gate.waiting[0].mb <= CAP) { const w = gate.waiting.shift()!; gate.used += w.mb; w.go(); } };
const acquire = (mb: number, signal?: AbortSignal) => new Promise<void>((go, no) => {
  const w = { mb, go }; gate.waiting.push(w); pump();
  signal?.addEventListener("abort", () => { const i = gate.waiting.indexOf(w); if (i >= 0) { gate.waiting.splice(i, 1); pump(); no(new Error("caller went away")); } }, { once: true });
});
const release = (mb: number) => { gate.used -= mb; pump(); };
const pause = (ms: number) => new Promise((r) => setTimeout(r, ms));

async function withSandbox(opts: { image?: string; memory: number; signal?: AbortSignal }, fn: (s: any) => Promise<CheckResult>): Promise<CheckResult> {
  const apiKey = process.env.BASETEN_API_KEY;
  if (!apiKey) return { status: "unavailable", output: "BASETEN_API_KEY is not set, so nothing was run." };
  const client = new SandboxClient({ apiKey, nodeUndici: !process.env.NODE_USE_ENV_PROXY });
  let name: string | undefined;
  const { signal, ...spec } = opts;
  try { await acquire(opts.memory, signal); } catch (e) { return { status: "error", output: String(e) }; }
  try {
    // Deletion is asynchronous, so a just-deleted sandbox can still count against the cap for a while.
    const create = () => client.create({ ...spec, labels: { app: "swarm-studies" }, lifecycle: { expirationPolicies: [{ type: "TTL_MAX_AGE", afterMs: 30 * 60_000, action: "DELETE" }] } });
    let s: Awaited<ReturnType<typeof create>> | undefined;
    for (let i = 0; !s; i++) try { s = await create(); } catch (e: any) { if (e?.status !== 429 || i >= 30) throw e; await pause(5000); }
    name = s.name;
    return await fn(s);
  } catch (e) {
    return { status: "error", output: clip(`Sandbox error: ${e instanceof Error ? e.message : String(e)}`) };
  } finally {
    if (name) await client.delete({ name }).catch(() => {});
    release(opts.memory);
  }
}

/** Start, then poll: a single long request is cut off by Baseten's edge at about two minutes. */
async function exec(s: any, command: string, timeoutMs: number, signal?: AbortSignal) {
  const p = await s.process.exec({ command, timeoutMs, keepAlive: true });
  for (const end = Date.now() + timeoutMs + 30_000; ; ) {
    if (signal?.aborted) throw new Error("caller went away");
    const r = await s.process.get({ identifier: p.pid }).catch((e: any) => { if (Date.now() > end || ![502, 503, 504].includes(e?.status)) throw e; });
    if (r && r.status !== "running") { const l = await s.process.logs({ identifier: p.pid }); return { exitCode: r.exitCode as number, stdout: l.stdout ?? r.stdout ?? "", stderr: l.stderr ?? r.stderr ?? "" }; }
    if (Date.now() > end) throw new Error(`timed out after ${timeoutMs / 1000}s`);
    await pause(1500);
  }
}

// SANDBOX=local runs checks on this machine instead of Baseten: Python in a local container (sandbox/docker/; no network,
// capped memory/CPU/processes, removed afterwards) and Lean natively under macOS sandbox-exec (sandbox/native/).
// Lean is native because a container VM cannot hold Mathlib in memory: every check would reload it from disk.
const DOCKER = process.env.SANDBOX === "local";
const LOCAL_CAP = Number(process.env.SANDBOX_DOCKER_MB) || 6144;
const LEAN_SLOTS = Number(process.env.SANDBOX_LEAN_SLOTS) || 2;
const leanGate = ((globalThis as any).__oqlean ??= { used: 0, waiting: [] }) as typeof gate;
const leanPump = () => { while (leanGate.waiting.length && leanGate.used + 1 <= LEAN_SLOTS) { leanGate.used++; leanGate.waiting.shift()!.go(); } };
async function leanNative(code: string, question: Question, signal?: AbortSignal): Promise<CheckResult> {
  await new Promise<void>((go, no) => {
    const w = { mb: 1, go }; leanGate.waiting.push(w); leanPump();
    signal?.addEventListener("abort", () => { const i = leanGate.waiting.indexOf(w); if (i >= 0) { leanGate.waiting.splice(i, 1); no(new Error("caller went away")); } }, { once: true });
  });
  const work = join(process.cwd(), ".lean", "work", randomUUID());
  try {
    mkdirSync(work, { recursive: true });
    writeFileSync(join(work, "Submission.lean"), code);
    const r = await new Promise<{ exitCode: number; out: string }>((resolve, reject) => {
      const p = spawn("bash", [join(process.cwd(), "sandbox", "native", "check.sh"), question.lean_module!, question.lean_theorem!, work], { detached: true, stdio: ["ignore", "pipe", "pipe"] });
      let out = "", timedOut = false;
      const kill = () => { try { process.kill(-p.pid!, "SIGKILL"); } catch {} };
      const t = setTimeout(() => { timedOut = true; kill(); }, 1_500_000); // includes waiting for another check's lake build
      signal?.addEventListener("abort", kill, { once: true });
      p.stdout.on("data", (d) => (out += d)); p.stderr.on("data", (d) => (out += d));
      p.on("error", (e) => (out += String(e)));
      p.on("close", (code) => { clearTimeout(t); signal?.removeEventListener("abort", kill);
        if (signal?.aborted) reject(new Error("caller went away")); else if (timedOut) reject(new Error("timed out")); else resolve({ exitCode: code ?? -1, out }); });
    });
    return { status: r.exitCode === 0 ? "passed" : r.exitCode === 5 ? "lemma" : "failed", output: clip(`exit ${r.exitCode}\n${r.out}`) };
  } finally { leanGate.used--; leanPump(); rmSync(work, { recursive: true, force: true }); }
}
const localGate = ((globalThis as any).__oqlocal ??= { used: 0, waiting: [] }) as typeof gate;
const localPump = () => { while (localGate.waiting.length && localGate.used + localGate.waiting[0].mb <= LOCAL_CAP) { const w = localGate.waiting.shift()!; localGate.used += w.mb; w.go(); } };
function docker(image: string, memory: number, files: Record<string, string>, command: string, timeoutMs: number, signal?: AbortSignal, user?: string, platform?: string): Promise<{ exitCode: number; stdout: string; stderr: string }> {
  return new Promise((resolve, reject) => {
    const w = { mb: memory, go: () => {
      const name = `oq-${randomUUID().slice(0, 12)}`, kill = () => { spawn("docker", ["kill", name], { stdio: "ignore" }).on("error", () => {}); };
      const p = spawn("docker", ["run", "--rm", "-i", "--name", name, "--network", "none", "--memory", `${memory}m`, "--cpus", "2", "--pids-limit", "512", ...(user ? ["--user", user] : []), ...(platform ? ["--platform", platform] : []), image, "bash", "-s"], { stdio: ["pipe", "pipe", "pipe"] });
      let stdout = "", stderr = "", timedOut = false;
      const t = setTimeout(() => { timedOut = true; kill(); }, timeoutMs);
      signal?.addEventListener("abort", kill, { once: true });
      p.stdout.on("data", (d) => (stdout += d)); p.stderr.on("data", (d) => (stderr += d));
      p.on("error", (e) => { stderr += String(e); });
      p.on("close", (code) => {
        clearTimeout(t); signal?.removeEventListener("abort", kill); localGate.used -= memory; localPump();
        if (signal?.aborted) return reject(new Error("caller went away"));
        if (timedOut) return reject(new Error(`timed out after ${timeoutMs / 1000}s`));
        resolve({ exitCode: code ?? -1, stdout, stderr });
      });
      const script = Object.entries(files).map(([path, content]) => `mkdir -p "$(dirname '${path}')" && base64 -d > '${path}' <<'B64'\n${Buffer.from(content).toString("base64").replace(/.{1,76}/g, "$&\n")}B64\n`).join("") + command + "\n";
      p.stdin.on("error", () => {}); p.stdin.end(script);
    } };
    localGate.waiting.push(w); localPump();
    signal?.addEventListener("abort", () => { const i = localGate.waiting.indexOf(w); if (i >= 0) { localGate.waiting.splice(i, 1); localPump(); reject(new Error("caller went away")); } }, { once: true });
  });
}
const local = async (fn: () => Promise<CheckResult>): Promise<CheckResult> => { try { return await fn(); } catch (e) { return { status: "error", output: clip(`Sandbox error: ${e instanceof Error ? e.message : String(e)}`) }; } };

/** Runs a script. "passed" means it exited 0, nothing more: the script's own assertions are what it establishes.
 *  `files` are written into the sandbox first (e.g. /tmp/best.json); stdout is also returned raw, unclipped up to 5 MB. */
export const runPython = (code: string, signal?: AbortSignal, timeoutMs = 120_000, files: Record<string, string> = {}): Promise<CheckResult> => DOCKER ? local(async () => {
  const r = await docker("oq-python:local", 2048, { ...files, "/tmp/check.py": code }, "cd /tmp && exec env -i PATH=/usr/local/bin:/usr/bin:/bin HOME=/tmp python3 -I /tmp/check.py", timeoutMs, signal, "65534:65534");
  return { status: r.exitCode === 0 ? "passed" : "failed", output: clip(`exit ${r.exitCode}\n${r.stdout}${r.stderr ? "\n[stderr]\n" + r.stderr : ""}`), stdout: r.stdout.slice(0, 5_000_000) };
}) : withSandbox({ image: PY_IMAGE, memory: 2048, signal }, async (s) => {
  for (const [path, content] of Object.entries(files)) await s.fs.write({ path, content });
  await s.fs.write({ path: "/tmp/check.py", content: code });
  const r = await exec(s, isolated("python3 -I /tmp/check.py"), timeoutMs, signal);
  return { status: r.exitCode === 0 ? "passed" : "failed", output: clip(`exit ${r.exitCode}\n${r.stdout}${r.stderr ? "\n[stderr]\n" + r.stderr : ""}`), stdout: String(r.stdout).slice(0, 5_000_000) };
});

export async function checkLean(code: string, question: Question, signal?: AbortSignal): Promise<CheckResult> {
  if (!question.lean_module || !question.lean_theorem) return { status: "unavailable", output: "This question has no Lean statement to check against." };
  if (question.lean_kind === "value") return { status: "unavailable", output: "This question asks for a value, so a person has to judge whether an answer is the intended one." };
  if (DOCKER) return local(() => leanNative(code, question, signal));
  return withSandbox({ image: LEAN_IMAGE, memory: 4096, signal }, async (s) => {
    await s.fs.write({ path: "/work/fc/Submission.lean", content: code });
    for (const f of ["check.sh", "Verify.lean"]) await s.fs.write({ path: `/work/${f}`, content: readFileSync(join(process.cwd(), "sandbox", f), "utf8") });
    const r = await exec(s, `bash /work/check.sh '${question.lean_module}' '${question.lean_theorem}'`, 700_000, signal);
    return { status: r.exitCode === 0 ? "passed" : r.exitCode === 5 ? "lemma" : "failed", output: clip(`exit ${r.exitCode}\n${r.stdout}\n${r.stderr}`) };
  });
}
