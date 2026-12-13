// When did a Lean run first have a passing proof, and how many tokens had it spent by then?
// PREREG: a Lean problem counts as solved only if the passing proof was posted in a round that ended within the token
// cap, and "tokens to solve" is the run's tokens at the end of that round (not at the end of the run: when a turn timed
// out while its check was queued, the runner noticed the pass a round later).
// Tokens per round come from the run's `curve` (runs from 2026-12-09 on) or else from its log in bench/logs/<tag>/.
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { logDirs, root } from "./paths.ts";
import { join, relative } from "node:path";

export type LeanResult = { round: number; tokens: number; withinBudget: boolean } | null;

type Log = { perRound: number[]; file: string };
const logCache = new Map<string, Map<string, Log>>();
export function logRounds(tag: string): Map<string, Log> {
  if (logCache.has(tag)) return logCache.get(tag)!;
  const map = new Map<string, Log>();
  for (const d of logDirs(tag)) {
    if (!existsSync(d)) continue;
    for (const f of readdirSync(d).filter((n) => n.endsWith(".log"))) {
      const text = readFileSync(join(d, f), "utf8");
      const id = text.match(/^run (run_[0-9a-f]+)/m)?.[1];
      if (!id) continue;
      const perRound: number[] = [];
      let r = 0;
      for (const l of text.split("\n")) {
        const m = l.match(/^round (\d+)\s*$/);
        if (m) { r = Number(m[1]); perRound[r] ??= 0; continue; }
        const t = l.match(/^ {2}[\w-]+ \[\w+\](?: hit the plan limit)?: .*?\((\d+) tokens\)/);
        if (t && r) perRound[r] += Number(t[1]);
      }
      map.set(id, { perRound, file: relative(root, join(d, f)) });
    }
  }
  logCache.set(tag, map);
  return map;
}

/** `run` is a row from GET /api/runs?experiment=<tag>; `board` is the run's board from GET /api/runs/<id>. */
export function leanResult(run: any, board: any[], tag: string): LeanResult {
  const passed = board.filter((c) => c.code_kind === "lean" && c.check_status === "passed").map((c) => Number(c.round));
  if (!passed.length) return null;
  const round = Math.min(...passed), cap = run.config?.maxTokens ?? Infinity;
  const curve: any[] = run.config?.curve ?? [];
  let tokens = curve.find((p) => p.round === round)?.tokens as number | undefined;
  if (tokens == null) {
    const per = logRounds(tag).get(run.id)?.perRound;
    if (per && per[round] != null) tokens = per.slice(1, round + 1).reduce((sum, n) => sum + n, 0);
  }
  if (tokens == null && round === Number(run.round)) tokens = run.tokens; // final round: the run total is that round's end
  if (tokens == null) throw new Error(`no per-round tokens for ${run.id} (no curve, no log)`);
  return { round, tokens, withinBudget: tokens <= cap };
}
