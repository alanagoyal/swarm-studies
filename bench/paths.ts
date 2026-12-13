import { existsSync } from "node:fs";
import { join, resolve } from "node:path";

export const root = resolve(import.meta.dirname, "..");
export const harness = resolve(process.env.XREF_DIR ?? join(root, "harness"));
export const local = join(root, "bench/local");
export const results = join(local, "results");

export function identifier(value: string) {
  if (!/^[a-zA-Z0-9][a-zA-Z0-9_.-]*$/.test(value ?? "")) {
    throw new Error(`Invalid experiment, problem, or setup name: ${value}`);
  }
  return value;
}

// New studies write only to bench/local. Read archived logs too for older
// runs whose database records predate per-round token accounting.
export function logDirs(tag: string) {
  return [local, join(root, "bench")].flatMap((dir) => {
    const logs = join(dir, "logs", identifier(tag));
    return [logs, join(logs, "superseded")];
  });
}

function loadHarnessEnv() {
  const file = join(harness, ".env.local");
  if (existsSync(file)) process.loadEnvFile(file);
  if (!process.env.SWARM_KEY) throw new Error("Set SWARM_KEY in harness/.env.local. See harness/README.md.");
  return process.env.API_URL || "http://127.0.0.1:3001";
}

export async function get(path: string) {
  const api = loadHarnessEnv();
  const response = await fetch(api + path, { headers: { authorization: `Bearer ${process.env.SWARM_KEY}` } });
  if (!response.ok) throw new Error(`GET ${path}: ${response.status} ${await response.text()}`);
  return response.json() as Promise<any>;
}
