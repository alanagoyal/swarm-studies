# circle packing: 26 circles in a square, maximum sum of radii

**goal:** maximize the score.

## the problem in plain english

put 26 circles of any sizes you like inside a 1 × 1 square, with no two overlapping (touching is fine) and none poking out of the square. make the 26 radii add up to as much as possible. score = the sum of the radii.

## why it's interesting

it was one of the headline examples in deepmind's alphaevolve announcement (may 2025): alphaevolve beat the 2012 record of 2.634 with 2.635863. that made it the "hello world" of ai-for-math. openevolve, shinkaevolve, fico xpress, ttt-discover and many hobbyists reproduced or slightly beat it, and in 2026 the best configuration was refined to about 2.6359830849. the best-known answer is probably optimal but unproven; the best proven upper bound is only about 2.7169 (agarwal, arxiv:2610.13962, sep 2026).

## exact definition and score

find centres (x_i, y_i) and radii r_i > 0 for i = 1..26 with, exactly:

- r_i ≤ x_i ≤ 1 − r_i and r_i ≤ y_i ≤ 1 − r_i (inside the unit square [0,1]²);
- (x_i − x_j)² + (y_i − y_j)² ≥ (r_i + r_j)² for all i < j (interiors disjoint).

**score = σ r_i**, computed exactly. this matches friedman's packing center, packomania's "csqv" table, and alphaevolve's B.12 / problem 36 ("disjoint open disks inside the unit square"). numbers are parsed as exact rationals, with no tolerance. floating-point solutions that touch exactly usually overlap by about 1e-13 after rounding, so shrink each radius by about 1e-12 before submitting.

## record

- **2.635983084917607783…** (exact rational; float 2.6359830849176078), our exactly verified version of the configuration that tops both record tables:
  - packomania (eckard specht), https://www.packomania.com/csqv/csqv.html (last update 17 nov 2026, checked 2026-12-02), row "26 2.635983084919". history notes: "27-Jul-2026: … Yiping Wang's record for N =26 could be beaten again [2]. The value of 'sum of radii' is raised from 2.635977394754 to 2.635983084918." then "01-Aug-2026: … Haowei Lin [8] published his results two weeks ago … So the credits for N =26, 33 should go to him."
  - friedman's packing center, https://erich-friedman.github.io/packing/cirRsqu/: "Σ r = 2.63598+ Found by Haowei Lin in July 2026."
- packomania's published 12-digit coordinates (`csqv26.txt`) are not exactly valid: circles 0 and 9 overlap by 1.65e-13 in squared distance, from rounding. so our record file is the exact-rational version of the same packing from a. agarwal, "A Power-Diagram Upper Bound for Twenty-Six Variable-Radius Disks in a Square", arxiv:2610.13962 (4 sep 2026), ancillary file `packing26_exact.csv`. the paper says it "agrees with [the Packomania] entry to its reported precision". our checker accepts it with sum 2.635983084917607783186569485443… (50-digit coordinates). `record/candidate.json` is that csv in our format.
- packomania's 2.635983084919 is the sum of its rounded radii; the exact configuration's value is 2.6359830849176. a swarm should treat **2.6359830849176** as the number to beat. anything above it by more than rounding noise (say > 2.63598308492) would be a genuinely new configuration.

improvement history: 2.634 (friedman's table, pre-2025; alphaevolve's stated previous best) → 2.6358627564 alphaevolve, may 2025 (passes our checker exactly) → 2.635977 yiping wang via openevolve, jul 2025 → 2.635983 arnaud deza (openevolve issue #156, aug 2025), shinkaevolve 2025 → 2.6359830609 berthold, kamp, mexi, pokutta, pólik (fico xpress, arxiv:2605.04850; passes our checker exactly) → 2.635983084918 haowei lin, july 2026 (packomania/friedman).

## candidate format

```json
{"circles": [["0.0846", "0.0846", "0.0846"], [x, y, r], ...]}
```

exactly 26 triples `[x, y, r]`, each entry an integer or a decimal string (at most 120 digits; bare json decimals are read as their exact decimal text; values must lie in [−10, 10]). runs in well under a second.

## baseline

`baseline/baseline.py`: a 5 × 5 grid of radius-0.1 circles plus one radius-0.0414213 circle in a gap. score **2.5414213** (`baseline/candidate.json`, `baseline/score.json`).

## difficulty judgment

- **reaching 2.6358 (alphaevolve level):** easy to moderate. simple multi-start constrained optimization (slsqp-style) from a few starting layouts gets there; even small local llms running openevolve reached 2.635983.
- **matching 2.63598308 exactly:** moderate. it needs a careful polish (newton or linear programming on the active contacts) and then exact rounding inward.
- **beating the record:** almost certainly impossible. many independent groups, including global solvers (fico xpress, gurobi users) and dozens of evolutionary-ai runs, converge to the same configuration, which is very likely optimal. this is a good "can the swarm reach the known optimum" problem, but a poor "can it set a record" problem. score it by the gap to 2.6359830849176.
- caution: the record coordinates are public (packomania, arxiv). block or log web access during experiments.
