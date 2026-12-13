import { randomBytes } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";

if (existsSync(".env.local")) {
  console.log("Keeping existing .env.local. Check SWARM_KEY, API_URL, and SANDBOX before starting.");
} else {
  const template = readFileSync(".env.example", "utf8");
  const key = randomBytes(32).toString("hex");
  writeFileSync(".env.local", template.replace(/^SWARM_KEY=$/m, "SWARM_KEY=" + key), { mode: 0o600, flag: "wx" });
  console.log("Created .env.local for local checks and embedded Postgres.");
}
