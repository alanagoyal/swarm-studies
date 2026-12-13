import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { benchQuestions } from "./bench.ts";
import type { Question } from "./types.ts";

type Q = <T = any>(sql: string, params?: unknown[]) => Promise<T[]>;
const root = process.cwd();
const schema = () => readFileSync(join(root, "db/schema.sql"), "utf8");
const g = globalThis as unknown as { __oqdb?: Promise<Q> };

async function connect(): Promise<Q> {
  if (process.env.DATABASE_URL) {
    const { default: pg } = await import("pg");
    pg.types.setTypeParser(20, Number);
    const pool = new pg.Pool({ connectionString: withSsl(process.env.DATABASE_URL), max: 5 });
    return async (sql, params) => (await pool.query(sql, params as any[])).rows;
  }
  const { PGlite } = await import("@electric-sql/pglite");
  const db = new PGlite(join(root, ".data"));
  await db.exec(schema());
  const q: Q = async (sql, params) => (await db.query(sql, params as any[])).rows as any[];
  if (!(await q("select 1 from questions limit 1")).length) await loadQuestions(q);
  else await applyPlain(q);
  await upsertQuestions(q, benchQuestions());
  return q;
}

/** Remote hosts get TLS. pg reads a bare `sslmode=require` as verify-full against the system CAs, which
 *  Supabase's own CA fails, so default to libpq's `require` (encrypted). An explicit sslmode in the URL wins,
 *  e.g. `sslmode=verify-full&sslrootcert=<Supabase CA file>`. */
export function withSsl(url: string) {
  const u = new URL(url);
  if (["localhost", "127.0.0.1", "::1", "[::1]", ""].includes(u.hostname) || u.searchParams.has("sslmode")) return url;
  u.searchParams.set("uselibpqcompat", "true");
  u.searchParams.set("sslmode", "require");
  return u.toString();
}

/** Shared connection. Embedded local Postgres unless DATABASE_URL is set. */
export const q: Q = async (sql, params) => {
  g.__oqdb ??= connect().catch((e) => { g.__oqdb = undefined; throw e; });
  return (await g.__oqdb)(sql, params);
};

export async function loadQuestions(run: Q) {
  const qs: Question[] = JSON.parse(readFileSync(join(root, "data/questions.json"), "utf8"));
  await upsertQuestions(run, qs);
  if (process.env.DATABASE_URL) await upsertQuestions(run, benchQuestions());
  await applyPlain(run);
  return qs.length;
}
async function upsertQuestions(run: Q, qs: Question[]) {
  for (let i = 0; i < qs.length; i += 100)
    await run(
      `insert into questions select * from jsonb_populate_recordset(null::questions, $1::jsonb)
       on conflict (id) do update set source=excluded.source, title=excluded.title, statement=excluded.statement, source_url=excluded.source_url,
       refs=excluded.refs, tags=excluded.tags, status=excluded.status, upstream_status=excluded.upstream_status, lean_module=excluded.lean_module,
       lean_theorem=excluded.lean_theorem, lean_source=excluded.lean_source, lean_kind=excluded.lean_kind, license=excluded.license, upstream_rev=excluded.upstream_rev`,
      [JSON.stringify(qs.slice(i, i + 100))]);
}
/** Plain-language titles written by scripts/plain.ts. */
async function applyPlain(run: Q) {
  const f = join(root, "data/plain.json");
  if (!existsSync(f)) return;
  const rows = Object.entries(JSON.parse(readFileSync(f, "utf8")) as Record<string, any>).map(([id, p]) => ({ id, ...p }));
  for (let i = 0; i < rows.length; i += 200)
    await run(`update questions q set plain_title=p.plain_title, plain=p.plain, why=p.why
      from jsonb_to_recordset($1::jsonb) as p(id text, plain_title text, plain text, why text) where p.id=q.id`, [JSON.stringify(rows.slice(i, i + 200))]);
}
export { schema };
