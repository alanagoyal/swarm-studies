// Copy runs, contributions, submissions, and checks from the embedded database in .data/ into DATABASE_URL, ids unchanged.
// Run scripts/db-load.ts first. Stop anything else using .data/ (PGlite allows one process). Safe to re-run: existing ids are skipped.
import { existsSync } from "node:fs";
if (existsSync(".env.local")) process.loadEnvFile(".env.local");
if (!process.env.DATABASE_URL) throw new Error("DATABASE_URL is not set");
const { q } = await import("../lib/db.ts");
const { PGlite } = await import("@electric-sql/pglite");
const local = new PGlite(".data");

const tables = [
  ["runs", "started_at"],
  ["contributions", "created_at"],
  ["submissions", "created_at"],
  ["checks", "created_at"],
] as const;
for (const [t, order] of tables) {
  const rows = (await local.query(`select * from ${t} order by ${order}, id`)).rows;
  let added = 0;
  for (let i = 0; i < rows.length; i += 200) {
    const r = await q(`insert into ${t} select * from jsonb_populate_recordset(null::${t}, $1::jsonb) on conflict (id) do nothing returning id`,
      [JSON.stringify(rows.slice(i, i + 200))]);
    added += r.length;
  }
  const [{ n }] = await q<{ n: number }>(`select count(*)::int n from ${t} where id = any($1)`, [rows.map((r: any) => r.id)]);
  console.log(`${t}: ${rows.length} local, ${added} added, ${n} present remotely`);
  if (n !== rows.length) throw new Error(`${t}: not every local row is in the remote database`);
}
await local.close();
process.exit(0);
