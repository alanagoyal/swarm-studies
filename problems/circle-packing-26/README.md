# Circle packing: 26 circles in a square, maximum sum of radii

**Goal:** maximize the score.

## The problem in plain English

Put 26 circles of any sizes you like inside a 1 × 1 square, with no two overlapping (touching is fine) and none poking out of the square. Make the 26 radii add up to as much as possible. Score = the sum of the radii.

## Why it's interesting

It was one of the headline examples in DeepMind's AlphaEvolve announcement (May 2025): AlphaEvolve beat the 2012 record of 2.634 with 2.635863. That made it the "hello world" of AI-for-math. OpenEvolve, ShinkaEvolve, FICO Xpress, TTT-Discover and many hobbyists reproduced or slightly beat it, and in 2026 the best configuration was refined to about 2.6359830849. The best-known answer is probably optimal but unproven; the best proven upper bound is only about 2.7169 (Agarwal, arXiv:2610.13962, Sep 2026).

## Exact definition and score

Find centres (x_i, y_i) and radii r_i > 0 for i = 1..26 with, exactly:

- r_i ≤ x_i ≤ 1 − r_i and r_i ≤ y_i ≤ 1 − r_i (inside the unit square [0,1]²);
- (x_i − x_j)² + (y_i − y_j)² ≥ (r_i + r_j)² for all i < j (interiors disjoint).

**score = Σ r_i**, computed exactly. This matches Friedman's Packing Center, Packomania's "csqv" table, and AlphaEvolve's B.12 / Problem 36 ("disjoint open disks inside the unit square"). Numbers are parsed as exact rationals, with no tolerance. Floating-point solutions that touch exactly usually overlap by about 1e-13 after rounding, so shrink each radius by about 1e-12 before submitting.

## Record

- **2.635983084917607783…** (exact rational; float 2.6359830849176078), our exactly verified version of the configuration that tops both record tables:
  - Packomania (Eckard Specht), https://www.packomania.com/csqv/csqv.html (last update 17 Nov 2026, checked 2026-12-02), row "26 2.635983084919". History notes: "27-Jul-2026: … Yiping Wang's record for N =26 could be beaten again [2]. The value of 'sum of radii' is raised from 2.635977394754 to 2.635983084918." Then "01-Aug-2026: … Haowei Lin [8] published his results two weeks ago … So the credits for N =26, 33 should go to him."
  - Friedman's Packing Center, https://erich-friedman.github.io/packing/cirRsqu/: "Σ r = 2.63598+ Found by Haowei Lin in July 2026."
- Packomania's published 12-digit coordinates (`csqv26.txt`) are not exactly valid: circles 0 and 9 overlap by 1.65e-13 in squared distance, from rounding. So our record file is the exact-rational version of the same packing from A. Agarwal, "A Power-Diagram Upper Bound for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (4 Sep 2026), ancillary file `packing26_exact.csv`. The paper says it "agrees with [the Packomania] entry to its reported precision". Our checker accepts it with sum 2.635983084917607783186569485443… (50-digit coordinates). `record/candidate.json` is that CSV in our format.
- Packomania's 2.635983084919 is the sum of its rounded radii; the exact configuration's value is 2.6359830849176. A swarm should treat **2.6359830849176** as the number to beat. Anything above it by more than rounding noise (say > 2.63598308492) would be a genuinely new configuration.

Improvement history: 2.634 (Friedman's table, pre-2025; AlphaEvolve's stated previous best) → 2.6358627564 AlphaEvolve, May 2025 (passes our checker exactly) → 2.635977 Yiping Wang via OpenEvolve, Jul 2025 → 2.635983 Arnaud Deza (OpenEvolve issue #156, Aug 2025), ShinkaEvolve 2025 → 2.6359830609 Berthold, Kamp, Mexi, Pokutta, Pólik (FICO Xpress, arXiv:2605.04850; passes our checker exactly) → 2.635983084918 Haowei Lin, July 2026 (Packomania/Friedman).

## Candidate format

```json
{"circles": [["0.0846", "0.0846", "0.0846"], [x, y, r], ...]}
```

Exactly 26 triples `[x, y, r]`, each entry an integer or a decimal string (at most 120 digits; bare JSON decimals are read as their exact decimal text; values must lie in [−10, 10]). Runs in well under a second.

## Baseline

`baseline/baseline.py`: a 5 × 5 grid of radius-0.1 circles plus one radius-0.0414213 circle in a gap. Score **2.5414213** (`baseline/candidate.json`, `baseline/score.json`).

## Difficulty judgment

- **Reaching 2.6358 (AlphaEvolve level):** easy to moderate. Simple multi-start constrained optimization (SLSQP-style) from a few starting layouts gets there; even small local LLMs running OpenEvolve reached 2.635983.
- **Matching 2.63598308 exactly:** moderate. It needs a careful polish (Newton or linear programming on the active contacts) and then exact rounding inward.
- **Beating the record:** almost certainly impossible. Many independent groups, including global solvers (FICO Xpress, Gurobi users) and dozens of evolutionary-AI runs, converge to the same configuration, which is very likely optimal. This is a good "can the swarm reach the known optimum" problem, but a poor "can it set a record" problem. Score it by the gap to 2.6359830849176.
- Caution: the record coordinates are public (Packomania, arXiv). Block or log web access during experiments.
