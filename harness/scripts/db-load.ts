// Create tables (in DATABASE_URL) and load data/questions.json. Safe to re-run; never drops anything.
import { existsSync } from "node:fs";
if (existsSync(".env.local")) process.loadEnvFile(".env.local");
if (!process.env.DATABASE_URL) throw new Error("DATABASE_URL is not set; the local database loads itself");
const { q, schema, loadQuestions } = await import("../lib/db.ts");
await q(schema());
console.log("loaded", await loadQuestions(q));
process.exit(0);
