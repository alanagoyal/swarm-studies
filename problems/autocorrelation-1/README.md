# First autocorrelation inequality: upper bound on the constant C₁

**Goal:** minimize the score.

## The problem in plain English

Draw a non-negative bump f on the interval from −1/4 to 1/4. Slide a copy of it across itself, and at each offset record the total "overlap mass" (the autoconvolution f∗f). The peak of that overlap curve is always at least C₁ times (area under f)², and the question is how big C₁ is. You attack it by designing a bump whose overlap curve is as flat as possible. Your score is peak ÷ area², and every valid bump proves C₁ ≤ score.

## Why it's interesting

C₁ controls how large a Sidon set can be (a set of numbers whose pairwise sums are all different), a classic topic in additive combinatorics. It is constant 1a in Terence Tao's crowdsourced table of optimization constants and Problem 2 in DeepMind's AlphaEvolve problem list. Matolcsi and Vinuesa's 1.50992 (2009) stood until AlphaEvolve (May 2025). It then became one of the most-contested AI benchmarks: ThetaEvolve, TTT-Discover, Together AI's EinsteinArena agents, and a dozen AI-assisted individuals have each shaved it further. The proven lower bound is 1.31 (Lean-checked, 2026), so the true value lies between 1.31 and 1.5027.

## Exact definition and score

C₁ is the largest constant with max_{−1/2 ≤ t ≤ 1/2} (f∗f)(t) ≥ C₁ (∫_{−1/4}^{1/4} f)² for every non-negative f supported on [−1/4, 1/4], where (f∗f)(t) = ∫ f(t−x) f(x) dx. (This is exactly the normalisation of AlphaEvolve's B.1 and of Tao's C_1a.)

A candidate is a non-negative step function on [−1/4, 1/4] with N equal steps of heights a_0, …, a_{N−1}. Only ratios matter, so there is no normalisation to satisfy. With step width w = 1/(2N), f∗f is piecewise linear with corners at multiples of w, and its value at the corners is w·(a∗a)_k. So the maximum is attained at a corner, and exactly

  **score = max(f∗f) / (∫f)² = 2N · max_k (a∗a)_k / (Σ a_i)²**,  where (a∗a)_k = Σ_i a_i a_{k−i}.

The checker scales the heights to integers and gets all 2N−1 values of a∗a from one exact big-integer square. It then re-adds the winning one term by term as a cross-check. It reports a float, the exact fraction (`score_exact`), and a 40-digit decimal rounded up.

## Record

- **1.502664613363157** (rounded up; exact 39104493905150013064544528629760/26023434342829914681000605772801 = 1.50266461336315690969…). This is a 2,097,152-step function by M. van Horn, refined by GPU L-BFGS from W. Kirschenman's 262,144-step function, with AI assistance.
- Source: open pull request https://github.com/teorth/optimizationproblems/pull/496 (opened 2026-12-01). Quote: "Improves the upper bound on the Sidon set autocorrelation constant C_1a from `1.502664613439360` ([Kir2026], `N = 262,144`) to `1.502664613363157*` (`N = 2,097,152`, `-7.6203e-11`)." Data: https://github.com/mvanhorn/beat-alphaevolve/tree/cef354d1d59d6bb0b7e818ec2726830d3134aca8/c1a_n2097152 (we checked the SHA-256 of the `.gz` against the PR).
- **Status caveat:** not yet merged. The best value in Tao's table itself (https://teorth.github.io/optimizationproblems/constants/1a.html, checked 2026-12-02) is **1.502664613439360** (Kirschenman, Nov 2026, 262,144 steps, Lean-checked). We reproduced that one exactly too (knot 271,058). The open PR beats it by 7.6e-11.
- `record/candidate.json` is the 2,097,152 integer heights (up to 10^12) decoded from `c1a_n2097152.i64le.gz` (15.7 MB). It passes with exactly the claimed fraction in about 4 s.

Improvement history (Tao's table): π/2 Schinzel–Schmidt 2002 → 1.50992 Matolcsi–Vinuesa 2009 → 1.5053 AlphaEvolve, May 2025 (600 steps) → 1.503164 AlphaEvolve, Dec 2025 → 1.503133 ThetaEvolve → 1.502870 TTT-Discover, Jan 2026 (30,000 steps) → 1.502863 Together AI → 1.5027435 EinsteinArena AgentDiscover, Oct 2026 (65,536 steps) → 1.5027435 Atris → … → 1.50266484 (Nov 2026, 262,144 steps) → 1.502664613439360 Kirschenman → 1.502664613363157 van Horn (open PR, 2,097,152 steps).

We checked the earlier published constructions with this checker. AlphaEvolve's 600-step function gives 1.5052939684… and TTT-Discover's 30,000 steps give 1.5028628983…, matching their papers. Float heights are read as exact decimals, so no tolerance issue arises; only non-negativity is required. TTT-Discover's file contains no negative heights.

## Candidate format

```json
{"values": [0, 3, "0.25", "1.5e-3", 17, ...]}
```

- `values`: N heights, each a non-negative integer or a non-negative decimal string (at most 60 digits and 40 decimal places). Bare JSON decimals are read as their exact decimal text. They must not all be zero.
- 1 ≤ N ≤ 2,500,000, and N × (digits of N·max²) must stay under 160 million digits. Roughly N ≤ 2,500,000 with 9–12 digit integer heights. Runtime: about 0.5 s at 262,144 steps, 4–6 s at 2–2.5 million steps.

## Baseline

`baseline/baseline.py` runs about 40 s of random single-step changes on a 50-step function. It starts from a constant function (score exactly 2) and keeps changes that don't increase the score. Score **1.710031866271329** (`baseline/candidate.json`, `baseline/score.json`).

## Difficulty judgment

- **Below 1.5099 (the 2009 human record):** moderate. It needs a few hundred steps and a decent minimax optimizer (a smoothed maximum with L-BFGS, or linear programming on the active corners).
- **Below 1.503 (TTT-Discover level):** hard but plausible for a swarm with good numerics and 10^4+ steps.
- **Beating the record:** very hard, and a grind. Improvements now come at the 1e-10 level from GPU optimization on millions of steps, so beating it mostly measures compute and persistence. The gap to the record is still a smooth, informative score.
- Caution: all record constructions are public. The experiment should block or log web access.
