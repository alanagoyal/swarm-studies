// Titles and links only: Open Problem Garden publishes no reuse license that we could find.
// "/op/hello" is a junk entry on the site.
// Honors its robots.txt Crawl-Delay of 10 seconds.
import { writeFileSync } from "node:fs";
import { setTimeout as sleep } from "node:timers/promises";
const BASE = "https://www.openproblemgarden.org";
const get = async (p: string) => { await sleep(10_000); const r = await fetch(BASE + p); if (!r.ok) throw new Error(`${r.status} ${p}`); return r.text(); };
const decode = (s: string) => s.replace(/<img[^>]*alt="([^"]*)"[^>]*>/g, "$1").replace(/<[^>]*>/g, "").replace(/&amp;/g, "&").replace(/&#0?39;/g, "'").replace(/&quot;/g, '"').replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/\s+/g, " ").trim();
const subjects = ["algebra", "analysis", "combinatorics", "geometry", "graph_theory", "group_theory", "logic", "number_theory", "partial_differential_equations", "theoretical_computer_science", "topology"];
const found = new Map<string, { title: string; tags: Set<string> }>();
for (const s of subjects) {
  let next: string | undefined = `/category/${s}`; let pages = 0;
  while (next && pages++ < 12) {
    let html: string;
    try { html = await get(next); } catch (e) { console.error("skip", next, String(e)); break; }
    for (const m of html.matchAll(/<a href="(\/op\/[^"#?]+)"[^>]*>([\s\S]*?)<\/a>/g)) {
      const t = decode(m[2]); if (!t) continue;
      const cur = found.get(m[1]) ?? { title: t, tags: new Set<string>() }; cur.tags.add(s.replace(/_/g, " ")); found.set(m[1], cur);
    }
    const n: RegExpExecArray | null = /<a href="(\/category\/[^"]+\?page=[^"]+)"[^>]*class="pager-next/.exec(html) ?? /class="pager-next[^>]*>\s*<a href="([^"]+)"/.exec(html);
    next = n?.[1].replace(/&amp;/g, "&");
  }
  console.log(s, found.size);
}
const rev = new Date().toISOString().slice(0, 10);
writeFileSync("data/opg.json", JSON.stringify([...found].filter(([path]) => path !== "/op/hello").map(([path, v]) => ({
  id: "opg-" + path.slice(4).toLowerCase().replace(/[^a-z0-9]+/g, "-"), source: "opg", title: v.title,
  statement: "Title only. Read the full statement at the source.", source_url: BASE + path, refs: [], tags: [...v.tags],
  status: "unknown", upstream_status: "listed on Open Problem Garden; current status not checked", lean_module: null, lean_theorem: null, lean_source: null, lean_kind: null,
  license: "Link only", upstream_rev: rev,
}))));
