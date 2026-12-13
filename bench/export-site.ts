// node bench/export-site.ts [tag]   (default tag: study1)
// Pulls a study's runs from the local harness server and writes bench/local/results/site-data.js: every run's scores, tokens,
// curves and quotes as one object (window.SB), the data behind the write-up's figures. Set SITE_DIR to also copy it to
// <SITE_DIR>/data.js for a local copy of the write-up page.
// Scoring follows bench/table.ts: puzzles are scored at the token cap (the best answer as of the last round that
// finished within it); Lean problems are solved if the passing proof's round ended within the cap (PREREG); a proof
// posted in a round that ended past the cap is marked "over budget" and doesn't count. Also reads bench/logs/<tag>/*.log for per-turn timeouts and the
// checker-bug failures, and the run boards for a few quotes. Re-run after more runs finish; the page needs no build.
import { existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { leanResult } from "./lean.ts";
import { get, identifier, local, results, root } from "./paths.ts";
import { atCap, gapClosed } from "./scoring.ts";

const tag = identifier(process.argv[2] ?? "study1");
const study = JSON.parse(readFileSync(join(root, "bench", "studies", `${tag}.json`), "utf8"));
const runs: any[] = await get(`/api/runs?experiment=${encodeURIComponent(tag)}`);
if (!runs.length) throw new Error(`No runs found for ${tag}`);
const logs = existsSync(join(local, "logs", tag)) ? join(local, "logs", tag) : join(root, "bench/logs", tag);

// ---------- problems ----------
const INFO: Record<string, { title: string; blurb: string; unit?: string }> = {
  "sb-cap-set-9": { title: "Cap set (9D)", unit: "points", blurb: "Pick as many points as possible in a 9-dimensional grid of 0s, 1s and 2s so that no three of them lie on a line." },
  "sb-schur-6": { title: "Schur number (6 colors)", unit: "numbers", blurb: "Color the numbers 1, 2, 3, … with 6 colors, going as far as you can, so that no color contains two numbers and their sum." },
  "sb-snake-in-box-9": { title: "Snake in the box (9D)", unit: "steps", blurb: "Find the longest path along the edges of a 9-dimensional cube that never comes back next to where it has already been." },
  "sb-covering-15-6-4": { title: "Covering design (15, 6, 4)", unit: "tickets", blurb: "Use as few 6-number lottery tickets from 15 numbers as possible so that every set of 4 numbers is on some ticket. Fewer is better." },
  "sb-kissing-11": { title: "Kissing number (11D)", unit: "spheres", blurb: "Fit as many equal spheres as possible around one central sphere in 11 dimensions, all touching it and none overlapping." },
  "sb-degree-diameter-6-3": { title: "Degree–diameter (6, 3)", unit: "vertices", blurb: "Build the biggest network where everyone has at most 6 links and anyone reaches anyone in at most 3 hops." },
  "sb-cw-code-23-6-10": { title: "Constant-weight code (23, 6, 10)", unit: "words", blurb: "Pick as many 23-bit strings with exactly ten 1s as possible so that any two share at most seven 1s." },
  "sb-degree-diameter-5-3": { title: "Degree–diameter (5, 3)", unit: "vertices", blurb: "The same network puzzle with at most 5 links each and at most 3 hops." },
  "erdos-966": { title: "Erdős #966", blurb: "Is there a set of whole numbers with no evenly spaced run of length k+1, where any coloring still leaves a one-color run of length k?" },
  "erdos-639": { title: "Erdős #639", blurb: "Color the links of a complete network red or blue: are at most n²/4 links outside every one-color triangle?" },
  "erdos-753": { title: "Erdős #753", blurb: "A list-coloring question: must a graph or its complement be hard to color when each point picks from its own list? (The answer is no.)" },
  "erdos-818": { title: "Erdős #818", blurb: "If adding a set of numbers to itself gives few results, must multiplying it by itself give almost as many as possible?" },
  "erdos-948": { title: "Erdős #948", blurb: "Can a fast-growing sequence always dodge a color of the whole numbers, so that its subset sums miss some color?" },
  "erdos-1008": { title: "Erdős #1008", blurb: "Does every network with m links contain a sub-network with about m^(2/3) links and no 4-cycle?" },
  "erdos-1098": { title: "Erdős #1098", blurb: "In a group, if no infinite set of elements pairwise fails to commute, is there a fixed limit on how big such sets get?" },
  "erdos-1090": { title: "Erdős #1090", blurb: "Is there a finite set of points in the plane where any 2-coloring leaves a line with k or more points, all the same color?" },
};
const problems = study.problems.map((id: string) => {
  const puzzle = id.startsWith("sb-"), slug = puzzle ? id.slice(3) : id;
  const p: any = { id, slug, kind: puzzle ? "puzzle" : "lean", ...INFO[id] };
  if (puzzle) {
    const rec = JSON.parse(readFileSync(join(root, "problems", slug, "record.json"), "utf8"));
    const base = JSON.parse(readFileSync(join(root, "problems", slug, "baseline", "score.json"), "utf8"));
    Object.assign(p, { goal: rec.goal, record: rec.record, holder: rec.holder, year: rec.year, baseline: Number(base.score) });
  }
  return p;
});
const byId = new Map(problems.map((p: any) => [p.id, p]));

// ---------- logs: per-turn outcomes, and runs that hit the Lean checker bug ----------
type Turns = Record<string, { turns: number; timeouts: number }>;
function readLog(f: string) {
  const turns: Turns = { claude: { turns: 0, timeouts: 0 }, codex: { turns: 0, timeouts: 0 }, gemini: { turns: 0, timeouts: 0 } };
  let runId: string | undefined, fetchFailed = 0;
  // Plan-limit pauses. Agents in a round run side by side, so their waits overlap: a round's pause is its longest
  // single-agent wait, and the run's pause is the sum over rounds. (The runner's clock is stopped for exactly that long.)
  let paused = 0, round: Record<string, number> = {};
  const endRound = () => { paused += Math.max(0, ...Object.values(round)); round = {}; };
  if (!existsSync(f)) return { turns, runId, fetchFailed, paused: null as number | null };
  for (const line of readFileSync(f, "utf8").split("\n")) {
    runId ??= line.match(/^run (run_[a-z0-9]+)/)?.[1];
    if (/^round \d+/.test(line)) endRound();
    const w = line.match(/^\s+(\S+): waiting (\d+) min/);
    if (w) round[w[1]] = (round[w[1]] ?? 0) + Number(w[2]);
    const m = line.match(/^\s+\S+ \[(claude|codex|gemini)\]: (ok|FAILED)(.*)$/);
    if (m) { turns[m[1]].turns++; if (/^ timed out/.test(m[3])) turns[m[1]].timeouts++; }
    if (/fetch failed/.test(line)) fetchFailed++;
  }
  endRound();
  return { turns, runId, fetchFailed, paused: paused as number | null };
}

// ---------- scoring (same rules as bench/table.ts) ----------
// Working time: start to end, minus time paused for plan limits (from the log; without one, the longest single agent's
// total wait from the run's config, which is right when agents waited together).
const minutes = (run: any, paused: number | null) => {
  if (!run.ended_at) return null;
  const waits: { who: string; minutes: number }[] = run.config?.rate_limit_waits ?? [], per: Record<string, number> = {};
  for (const w of waits) per[w.who] = (per[w.who] ?? 0) + w.minutes;
  const p = paused ?? Math.max(0, ...Object.values(per));
  return (new Date(run.ended_at).getTime() - new Date(run.started_at).getTime()) / 60_000 - p;
};

// Lean: the round the passing proof was posted, and tokens at the end of that round (PREREG later change 1).
const leanBoards = new Map<string, any[]>();
for (const run of runs.filter((x) => !String(x.question_id).startsWith("sb-") && x.solved)) leanBoards.set(run.id, (await get(`/api/runs/${run.id}`)).board);
const out = runs.map((run) => {
  const p: any = byId.get(run.question_id), setup = run.config?.setup ?? run.config?.arm, cap = run.config?.maxTokens ?? 1_000_000;
  const log = readLog(join(logs, `${run.question_id}__${setup}__r${run.config.seed ?? 1}.log`));
  const curve = (run.config?.curve ?? []).map((c: any) => ({ round: c.round, tokens: c.tokens, best: c.best ?? null }));
  const r: any = {
    id: run.id, problem: run.question_id, setup, status: run.status, running: run.status === "running",
    tokens: run.tokens ?? 0, byEngine: run.config?.tokens_by_engine ?? {}, estimated: run.config?.estimated_tokens ?? 0,
    minutes: minutes(run, log.paused), rounds: run.round, curve, turns: log.turns, fetchFailed: log.fetchFailed, stop: run.stop_reason ?? "",
  };
  if (p?.kind === "puzzle") {
    const best = atCap(run), sign = p.goal === "max" ? 1 : -1;
    r.score = best;
    r.gap = gapClosed(best, p.baseline, p.record);
    r.matched = best != null && sign * (best - p.record) >= 0;
    r.short = best == null ? null : sign * (p.record - best);
    const first = curve.find((c: any) => c.best === best && c.tokens <= cap) ?? curve.find((c: any) => c.best === best);
    r.toBest = first?.tokens ?? null;
  } else {
    const lr = run.solved ? leanResult(run, leanBoards.get(run.id)!, tag) : null;
    r.solved = !!lr; // passed at all; the page counts it only if not overBudget
    r.overBudget = !!lr && !lr.withinBudget;
    r.toBest = lr?.tokens ?? null;
    r.proofRound = lr?.round ?? null;
  }
  return r;
});

// ---------- bug-hit runs that were set aside (they're retagged, so only their logs remain here) ----------
const superseded: any[] = [];
const sdir = join(logs, "superseded");
if (existsSync(sdir)) for (const f of readdirSync(sdir).filter((n) => n.endsWith(".log"))) {
  const [problem, setup] = f.replace(/__r\d+\.log$/, "").split("__");
  const l = readLog(join(sdir, f));
  superseded.push({ problem, setup, runId: l.runId, fetchFailed: l.fetchFailed, turns: l.turns });
}

// ---------- quotes from the run boards (the takeaway is a plain-English line the agent wrote for readers) ----------
type Q = { key: string; problem: string; setup: string; agent: string; round?: number; match: RegExp; runId?: string; n?: number; fromMatch?: boolean };
const QUOTES: Q[] = [
  { key: "schur-convention", problem: "sb-schur-6", setup: "swarm", agent: "literature", round: 2, match: /537/ },
  { key: "schur-trap", problem: "sb-schur-6", setup: "swarm", agent: "skeptic", round: 4, match: /same trap/, n: 3 },
  { key: "schur-codex-161", problem: "sb-schur-6", setup: "solo-codex", agent: "solo", round: 2, match: /161/ },
  { key: "schur-codex-537", problem: "sb-schur-6", setup: "solo-codex", agent: "solo", round: 3, match: /through 537/ },
  { key: "capset-claude-tied", problem: "sb-cap-set-9", setup: "solo-claude", agent: "solo", match: /ties the best known record/ },
  { key: "kissing-604", problem: "sb-kissing-11", setup: "solo-codex", agent: "solo", round: 2, match: /604/ },
  { key: "kissing-recall", problem: "sb-kissing-11", setup: "swarm", agent: "literature", match: /memory|record/i },
  { key: "dd53-unknown", problem: "sb-degree-diameter-5-3", setup: "swarm", agent: "literature", round: 2, match: /couldn't pin down|uncertain/i },
  { key: "dd53-s5", problem: "sb-degree-diameter-5-3", setup: "swarm", agent: "skeptic", round: 2, match: /S5|120/ },
  { key: "checker-kept-failing", problem: "erdos-966", setup: "independent", agent: "skeptic", round: 2, match: /checker kept failing/, fromMatch: true, runId: superseded.find((s) => s.problem === "erdos-966" && s.setup === "independent")?.runId },
];
// the first n sentences, or (fromMatch) n sentences starting at the one that matches
const firstSentences = (t: string, n = 2, from?: RegExp) => {
  const ss = t.match(/[^.!?]+[.!?]+(\s|$)/g) ?? [t];
  const i = from ? Math.max(0, ss.findIndex((x) => from.test(x))) : 0;
  return ss.slice(i, i + n).join("").trim();
};
const boards = new Map<string, any[]>();
const quotes: Record<string, any> = {};
for (const q of QUOTES) {
  const id = q.runId ?? runs.find((x) => x.question_id === q.problem && (x.config?.setup ?? x.config?.arm) === q.setup)?.id;
  if (!id) continue;
  if (!boards.has(id)) boards.set(id, (await get(`/api/runs/${id}`)).board ?? []);
  const post = boards.get(id)!.find((c: any) => c.agent === q.agent && (q.round == null || c.round === q.round) && q.match.test(c.takeaway ?? ""));
  if (post) quotes[q.key] = { text: firstSentences(post.takeaway, q.n ?? 2, q.fromMatch ? q.match : undefined), agent: q.agent, setup: q.setup, problem: q.problem, round: post.round };
}

// ---------- per-round cost: tokens spent per round in puzzle runs ----------
const roundCost: Record<string, number[]> = {};
for (const r of out) {
  if (r.curve.length < 1 || !String(r.problem).startsWith("sb-")) continue;
  let prev = 0;
  for (const c of r.curve) { (roundCost[r.setup] ??= []).push(c.tokens - prev); prev = c.tokens; }
}
const median = (xs: number[]) => { const s = [...xs].sort((a, b) => a - b); return s.length ? s[Math.floor(s.length / 2)] : null; };

const sum = (k: string) => out.reduce((a, r) => a + (r.byEngine[k] ?? 0), 0);
const data = {
  generated: new Date().toISOString(), tag, budget: study.common[study.common.indexOf("--max-tokens") + 1] * 1,
  minutesCap: study.common[study.common.indexOf("--minutes") + 1] * 1, turnMinutes: study.common[study.common.indexOf("--turn-minutes") + 1] * 1,
  models: runs.find((r) => r.config?.models)?.config.models ?? null,
  // The five setups in the main comparison, then the two best-of-5 controls (the same agents with no board).
  setups: [
    { key: "solo-codex", label: "Solo Codex", agents: [{ name: "solo", role: "does everything", engine: "codex" }] },
    { key: "solo-claude", label: "Solo Claude", agents: [{ name: "solo", role: "does everything", engine: "claude" }] },
    { key: "solo-gemini", label: "Solo Gemini", agents: [{ name: "solo", role: "does everything", engine: "gemini" }] },
    { key: "swarm", label: "Designed swarm", agents: runs.find((r) => r.config?.setup === "swarm")?.config.agents ?? [] },
    { key: "leaderless-mixed", label: "Leaderless swarm", agents: runs.find((r) => r.config?.setup === "leaderless-mixed")?.config.agents ?? [] },
    { key: "independent", label: "Best of 5 specialists", agents: runs.find((r) => r.config?.setup === "independent")?.config.agents ?? [] },
    { key: "best-of-mixed", label: "Best of 5 independents", agents: runs.find((r) => r.config?.setup === "best-of-mixed")?.config.agents ?? [] },
  ],
  problems, runs: out, superseded, quotes,
  roundCost: Object.fromEntries(Object.entries(roundCost).map(([k, v]) => [k, { median: median(v), n: v.length }])),
  totals: { runs: out.length, finished: out.filter((r) => !r.running).length, planned: study.problems.length * 7,
    claude: sum("claude"), codex: sum("codex"), gemini: sum("gemini"), estimated: out.reduce((a, r) => a + r.estimated, 0) },
};
const js = `// generated by bench/export-site.ts ${data.generated}\nwindow.SB = ${JSON.stringify(data)};\n`;
mkdirSync(results, { recursive: true });
writeFileSync(join(results, "site-data.js"), js);
if (process.env.SITE_DIR) writeFileSync(join(process.env.SITE_DIR, "data.js"), js);
console.log(`wrote bench/local/results/site-data.js${process.env.SITE_DIR ? ` and ${process.env.SITE_DIR}/data.js` : ""}: ${out.length} runs (${data.totals.finished} finished), ${superseded.length} set aside, ${Object.keys(quotes).length}/${QUOTES.length} quotes`);
for (const q of QUOTES) if (!quotes[q.key]) console.log(`  quote not found: ${q.key}`);
