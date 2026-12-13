# Erdős minimum overlap problem: upper bound on the constant M

**Goal:** minimize the score.

## The problem in plain English

Split the numbers 1 to 2n into two equal halves, A and B. Now slide B along the number line by some amount k and count how many numbers of A land on a number of B. Erdős asked: however cleverly you split, there is always some slide with a lot of overlap, so how small can you make the *largest* overlap? As n grows, the best possible largest overlap is about M·n, and nobody knows the constant M exactly. You attack it by drawing a "density" profile (a step function between 0 and 1); the score is that profile's worst overlap, and every valid profile proves M ≤ score.

## Why it's interesting

The problem is Erdős's from 1955 (Erdős Problem #36). The upper bound stood at Haugland's 0.380927 (2016) until AI systems took it up. AlphaEvolve (Google DeepMind, May 2025) nudged it to 0.380924. Since then it has turned into a live race among AI-assisted researchers on Terence Tao's crowdsourced table of optimization constants. Bounds are now being shaved in the 10th to 12th decimal place, sometimes several times a day. The best lower bound is 0.379005 (White 2022), so the true value lies in a window about 0.002 wide.

## Exact definition and score

Following Haugland (2016) and the AlphaEvolve / Tao formulation (constant C₅ in arXiv:2511.02864, C_1b in Tao's table), M equals the infimum, over measurable h: [0,2] → [0,1] with ∫h = 1, of

  sup over real s of ∫ h(x) · g(x + s) dx,  where g = 1 − h on [0,2], and h and g are 0 outside [0,2].

(The AlphaEvolve version uses f on [−1,1] with ∫f = 1; it is the same thing shifted.) A candidate is a step function with N equal steps of width 2/N and heights h_0, …, h_{N−1}. The overlap is affine between shifts that are whole multiples of 2/N, so the supremum is attained at one of them and the score is exactly

  **score = (2/N) · max over integers k of Σ_i h_i · (1 − h_{i+k})**  (terms with i+k outside 0..N−1 count as 0).

Constraints, checked exactly: 0 ≤ h_i ≤ 1, and Σ h_i = N/2 (that is, ∫h = 1). The checker converts all heights to integers over a common denominator and gets every shift's overlap at once from one exact big-integer product. It then re-adds the winning shift term by term as a cross-check. It reports the score as a float, as an exact fraction (`score_exact`), and as a 40-digit decimal rounded up.

## Record

- **0.380855634696143889** (rounded up; exact 4542105949866361627122242015634775/11926056846947182209280983756177408 = 0.38085563469614388803…), F. Malko, 2 Dec 2026, a 37,632-step function refining W. Kirschenman's 18,816-step one. It was found with AI assistance (AAMR, Codex).
- Source: Zenodo deposit https://doi.org/10.5281/zenodo.24758699 (published 2026-12-02), also submitted as open pull request https://github.com/teorth/optimizationproblems/pull/520. Quote: "We give a rational step function which bounds the Erdős minimum overlap constant above by $0.380855634696143889$."
- **Status caveat:** this is one day old and not yet merged into Tao's table. The best value in the table itself today is 0.3808556354252174* (Sonny, 30 Nov 2026, Zenodo 10.5281/zenodo.24669133). We reproduced that one exactly too. The asterisk means "minimal verification". We use Malko's construction because it is published, lower, and our checker reproduces its claimed fraction exactly.
- `record/candidate.json` is Malko's `anc/witness.json` (integer numerators over denominator 2^50), renamed to our format. It passes with exactly the claimed value.

Improvement history (from https://teorth.github.io/optimizationproblems/constants/1b.html and the PRs): 0.5 Erdős 1955 → 0.4 (Motzkin, Ralston, Selfridge 1956) → 0.382002 Haugland 1996 → 0.380927 Haugland 2016 (51 steps) → 0.380924 AlphaEvolve 2025 (95 steps) → 0.380876 TTT-Discover, Jan 2026 (600 steps) → 0.380871 Together AI → 0.380868 SimpleTES → 0.38085857 EinsteinArena agents, Aug 2026 → 0.38085855 Atris (114,688 steps) → … → 0.3808556354 Kirschenman / Samar / Sonny, late Nov 2026 (18k–150k steps) → open PRs #494 (0.3808556353069743, 602,112 steps), #513 (0.380855635307967949, 1,204,224 steps), #520 (0.380855634696143889, 37,632 steps).

Tolerance note: the floating-point constructions from AlphaEvolve and TTT-Discover do not satisfy Σh = N/2 exactly (TTT-Discover's 600 heights are off by about 1.5e-14), so our checker rejects them as published. Their authors' numpy checks compared float sums. All records since November 2026 are exact rationals.

## Candidate format

```json
{"denominator": 1000, "values": [0, 0, 512, 873, "1000", "0.5e3", ...]}
```

- `values`: the N step heights, each a non-negative integer or a decimal string (for example `"0.123"`, `"1.5e-3"`; at most 60 digits and 40 decimal places). Bare JSON decimals are read as their exact decimal text.
- `denominator` (optional, default 1): a positive integer, at most 40 digits. Height i is `values[i] / denominator`.
- 2 ≤ N ≤ 2,500,000, and N × (digits of the largest possible overlap sum) must stay under 160 million digits. Roughly N ≤ 2,000,000 with 10^16 denominators, or N ≤ 1,500,000 with 10^22. The sum of heights must equal exactly N/2. The easiest way is integer numerators with Σ numerators = N·denominator/2, fixing the last few cells to absorb rounding.
- Runtime: 0.1 s for the record (37,632 steps), about 4 s for 1.2 million steps.

## Baseline

`baseline/baseline.py` runs about 40 s of local search on a 40-step function with heights k/1000. It starts at h = 1/2 and moves mass between pairs of steps while the worst overlap does not grow. Score **0.42964365** (`baseline/candidate.json`, `baseline/score.json`).

## Difficulty judgment

- **Reaching about 0.3810 (Haugland level):** moderate. It needs the right idea (a few hundred steps plus a minimax solver such as linear programming on the active shifts, or a smoothed maximum with gradient descent), not luck.
- **Reaching 0.38086–0.38088 (TTT-Discover / Together level, early 2026):** hard but realistic for a swarm with a good optimizer and a few thousand steps.
- **Beating the record:** very hard. The current race is a grind at the 1e-10 to 1e-12 level, run by many AI-assisted competitors using 10^4–10^6 steps, GPU L-BFGS, and exact rational rounding. Beating it mostly measures optimization stamina and compute, not insight. It is still a useful continuous "how close did you get" score, because the gap to the record is smooth.
- Caution: all record constructions are public (GitHub, Zenodo). A swarm with web access could simply download and refine one. The experiment should block or log web access.
