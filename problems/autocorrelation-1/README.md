# first autocorrelation inequality: upper bound on the constant C₁

**goal:** minimize the score.

## the problem in plain english

draw a non-negative bump f on the interval from −1/4 to 1/4. slide a copy of it across itself, and at each offset record the total "overlap mass" (the autoconvolution f∗f). the peak of that overlap curve is always at least C₁ times (area under f)², and the question is how big C₁ is. you attack it by designing a bump whose overlap curve is as flat as possible. your score is peak ÷ area², and every valid bump proves C₁ ≤ score.

## why it's interesting

C₁ controls how large a sidon set can be (a set of numbers whose pairwise sums are all different), a classic topic in additive combinatorics. it is constant 1a in terence tao's crowdsourced table of optimization constants and problem 2 in deepmind's alphaevolve problem list. matolcsi and vinuesa's 1.50992 (2009) stood until alphaevolve (may 2025). it then became one of the most-contested ai benchmarks: thetaevolve, ttt-discover, together ai's einsteinarena agents, and a dozen ai-assisted individuals have each shaved it further. the proven lower bound is 1.31 (lean-checked, 2026), so the true value lies between 1.31 and 1.5027.

## exact definition and score

C₁ is the largest constant with max_{−1/2 ≤ t ≤ 1/2} (f∗f)(t) ≥ C₁ (∫_{−1/4}^{1/4} f)² for every non-negative f supported on [−1/4, 1/4], where (f∗f)(t) = ∫ f(t−x) f(x) dx. (this is exactly the normalization of alphaevolve's B.1 and of tao's C_1a.)

a candidate is a non-negative step function on [−1/4, 1/4] with N equal steps of heights a_0, …, a_{N−1}. only ratios matter, so there is no normalization to satisfy. with step width w = 1/(2N), f∗f is piecewise linear with corners at multiples of w, and its value at the corners is w·(a∗a)_k. so the maximum is attained at a corner, and exactly

  **score = max(f∗f) / (∫f)² = 2N · max_k (a∗a)_k / (σ a_i)²**,  where (a∗a)_k = Σ_i a_i a_{k−i}.

the checker scales the heights to integers and gets all 2N−1 values of a∗a from one exact big-integer square. it then re-adds the winning one term by term as a cross-check. it reports a float, the exact fraction (`score_exact`), and a 40-digit decimal rounded up.

## record

- **1.502664613363157** (rounded up; exact 39104493905150013064544528629760/26023434342829914681000605772801 = 1.50266461336315690969…). this is a 2,097,152-step function by m. van horn, refined by gpu l-bfgs from w. kirschenman's 262,144-step function, with ai assistance.
- source: open pull request https://github.com/teorth/optimizationproblems/pull/496 (opened 2026-12-01). quote: "Improves the upper bound on the Sidon set autocorrelation constant C_1a from `1.502664613439360` ([Kir2026], `N = 262,144`) to `1.502664613363157*` (`N = 2,097,152`, `-7.6203e-11`)." data: https://github.com/mvanhorn/beat-alphaevolve/tree/cef354d1d59d6bb0b7e818ec2726830d3134aca8/c1a_n2097152 (we checked the sha-256 of the `.gz` against the pr).
- **status caveat:** not yet merged. the best value in tao's table itself (https://teorth.github.io/optimizationproblems/constants/1a.html, checked 2026-12-02) is **1.502664613439360** (kirschenman, nov 2026, 262,144 steps, lean-checked). we reproduced that one exactly too (knot 271,058). the open pr beats it by 7.6e-11.
- `record/candidate.json` is the 2,097,152 integer heights (up to 10^12) decoded from `c1a_n2097152.i64le.gz` (15.7 MB). it passes with exactly the claimed fraction in about 4 s.

improvement history (tao's table): π/2 schinzel–schmidt 2002 → 1.50992 matolcsi–vinuesa 2009 → 1.5053 alphaevolve, may 2025 (600 steps) → 1.503164 alphaevolve, dec 2025 → 1.503133 thetaevolve → 1.502870 ttt-discover, jan 2026 (30,000 steps) → 1.502863 together ai → 1.5027435 einsteinarena agentdiscover, oct 2026 (65,536 steps) → 1.5027435 atris → … → 1.50266484 (nov 2026, 262,144 steps) → 1.502664613439360 kirschenman → 1.502664613363157 van horn (open pr, 2,097,152 steps).

we checked the earlier published constructions with this checker. alphaevolve's 600-step function gives 1.5052939684… and ttt-discover's 30,000 steps give 1.5028628983…, matching their papers. float heights are read as exact decimals, so no tolerance issue arises; only non-negativity is required. ttt-discover's file contains no negative heights.

## candidate format

```json
{"values": [0, 3, "0.25", "1.5e-3", 17, ...]}
```

- `values`: N heights, each a non-negative integer or a non-negative decimal string (at most 60 digits and 40 decimal places). bare json decimals are read as their exact decimal text. they must not all be zero.
- 1 ≤ N ≤ 2,500,000, and N × (digits of N·max²) must stay under 160 million digits. roughly N ≤ 2,500,000 with 9–12 digit integer heights. runtime: about 0.5 s at 262,144 steps, 4–6 s at 2–2.5 million steps.

## baseline

`baseline/baseline.py` runs about 40 s of random single-step changes on a 50-step function. it starts from a constant function (score exactly 2) and keeps changes that don't increase the score. score **1.710031866271329** (`baseline/candidate.json`, `baseline/score.json`).

## difficulty judgment

- **below 1.5099 (the 2009 human record):** moderate. it needs a few hundred steps and a decent minimax optimizer (a smoothed maximum with l-bfgs, or linear programming on the active corners).
- **below 1.503 (ttt-discover level):** hard but plausible for a swarm with good numerics and 10^4+ steps.
- **beating the record:** very hard, and a grind. improvements now come at the 1e-10 level from gpu optimization on millions of steps, so beating it mostly measures compute and persistence. the gap to the record is still a smooth, informative score.
- caution: all record constructions are public. the experiment should block or log web access.
