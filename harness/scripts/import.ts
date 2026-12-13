// Usage: node scripts/import.ts <formal-conjectures dir> <erdos problems.yaml> <fc rev> <erdos rev>
// Writes data/questions.json. Open Problem Garden titles come from scripts/import-opg.ts.
import { existsSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { parse } from "yaml";
import { erdosStatus, parseLean } from "../lib/parse.ts";
import type { Question } from "../lib/types.ts";

const [dir, yamlPath, fcRev, erdosRev] = process.argv.slice(2);
if (!erdosRev) throw new Error("need: <fc dir> <problems.yaml> <fc rev> <erdos rev>");
const erdos = new Map<string, any>((parse(readFileSync(yamlPath, "utf8")) as any[]).map((p) => [String(p.number), p]));
const SETS = { erdos: "ErdosProblems", kourovka: "Kourovka", mathoverflow: "Mathoverflow", oeis: "OEIS", wikipedia: "Wikipedia" } as const;
const out: Question[] = [];
const skipped: string[] = [];
for (const [source, folder] of Object.entries(SETS)) {
  for (const f of readdirSync(join(dir, "FormalConjectures", folder)).filter((f) => f.endsWith(".lean")).sort()) {
    const src = readFileSync(join(dir, "FormalConjectures", folder, f), "utf8");
    const p = parseLean(src);
    const stem = f.replace(/\.lean$/, "");
    const main = p.theorems.find((t) => t.category === "open") ?? p.theorems[0];
    if (!main) { skipped.push(`${folder}/${f}`); continue; }
    const e = source === "erdos" ? erdos.get(stem) : undefined;
    const status = e ? erdosStatus(e.status?.state ?? "") : main.category;
    // For a problem listed as solved, show the headline theorem rather than an open variant.
    const shown = status === "solved" ? p.theorems[0] : main;
    out.push({
      id: `${source}-${stem.toLowerCase().replace(/[^a-z0-9]+/g, "-")}`, source,
      title: p.title || stem, statement: shown.doc || p.moduleDoc,
      source_url: source === "erdos" ? `https://www.erdosproblems.com/${stem}` : p.urls[0] ?? `https://github.com/google-deepmind/formal-conjectures/blob/${fcRev}/FormalConjectures/${folder}/${f}`,
      refs: p.urls, tags: e?.tags ?? [], status, upstream_status: e?.status?.state ?? `formal-conjectures: ${main.category}`,
      lean_module: `FormalConjectures.${folder}.${/^[A-Za-z_]\w*$/.test(stem) ? stem : `«${stem}»`}`,
      lean_theorem: shown.name, lean_source: src, lean_kind: shown.kind,
      license: source === "erdos" ? "Apache-2.0 (formal-conjectures, erdosproblems database)" : source === "kourovka" ? "CC BY 4.0 (formal-conjectures)" : "CC BY-SA 4.0 (source) via formal-conjectures",
      upstream_rev: source === "erdos" ? `${fcRev.slice(0, 12)}+${erdosRev.slice(0, 12)}` : fcRev.slice(0, 12),
    });
  }
}
// Erdős problems nobody has formalized yet: the database carries no statement, so keep a link.
const have = new Set(out.map((q) => q.id));
for (const [n, e] of erdos) if (!have.has(`erdos-${n}`)) out.push({
  id: `erdos-${n}`, source: "erdos", title: `Erdős Problem ${n}`, statement: "Link only. Read the full statement at the source.",
  source_url: `https://www.erdosproblems.com/${n}`, refs: [], tags: e.tags ?? [], status: erdosStatus(e.status?.state ?? ""), upstream_status: e.status?.state ?? null,
  lean_module: null, lean_theorem: null, lean_source: null, lean_kind: null, license: "Apache-2.0 (erdosproblems database)", upstream_rev: erdosRev.slice(0, 12),
});
if (existsSync("data/opg.json")) out.push(...JSON.parse(readFileSync("data/opg.json", "utf8")));
const ids = new Set(out.map((q) => q.id));
if (ids.size !== out.length) throw new Error("duplicate question ids");
writeFileSync("data/questions.json", JSON.stringify(out));
const table: Record<string, Record<string, number>> = {};
for (const q of out) ((table[q.source] ??= {})[q.status] ??= 0), table[q.source][q.status]++;
console.table(table);
console.log(`${out.length} questions; ${skipped.length} files had no research theorem`, skipped.slice(0, 5));
