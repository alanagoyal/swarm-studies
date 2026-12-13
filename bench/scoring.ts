type Point = { tokens: number; best: number | null };
type PuzzleRun = { best?: number | null; config: { curve?: Point[]; maxTokens?: number } };

// Budgets are checked between rounds. The original study used the first
// round as a fallback if even that round exceeded the cap.
export function atCap(run: PuzzleRun) {
  const { maxTokens, curve } = run.config;
  if (!maxTokens || !curve?.length) return run.best ?? null;
  return (curve.findLast((point) => point.tokens <= maxTokens) ?? curve[0]).best;
}

// Minimization problems have a negative denominator.
export function gapClosed(best: number | null, baseline: number, record: number) {
  if (!Number.isFinite(baseline) || !Number.isFinite(record) || baseline === record) {
    throw new Error(`Expected distinct numeric baseline and record, got ${baseline} and ${record}`);
  }
  return best === null ? 0 : (best - baseline) / (record - baseline);
}
