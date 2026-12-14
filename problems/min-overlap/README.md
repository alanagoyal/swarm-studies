# erdős minimum overlap problem: upper bound on the constant M

**goal:** minimize the score.

## the problem in plain english

split the numbers 1 to 2n into two equal halves, A and B. now slide B along the number line by some amount k and count how many numbers of A land on a number of B. erdős asked: however cleverly you split, there is always some slide with a lot of overlap, so how small can you make the *largest* overlap? as n grows, the best possible largest overlap is about M·n, and nobody knows the constant M exactly. you attack it by drawing a "density" profile (a step function between 0 and 1); the score is that profile's worst overlap, and every valid profile proves M ≤ score.

## why it's interesting

the problem is erdős's from 1955 (erdős problem #36). the upper bound stood at haugland's 0.380927 (2016) until ai systems took it up. alphaevolve (google deepmind, may 2025) nudged it to 0.380924. since then it has turned into a live race among ai-assisted researchers on terence tao's crowdsourced table of optimization constants. bounds are now being shaved in the 10th to 12th decimal place, sometimes several times a day. the best lower bound is 0.379005 (white 2022), so the true value lies in a window about 0.002 wide.

## exact definition and score

following haugland (2016) and the alphaevolve / tao formulation (constant C₅ in arxiv:2511.02864, C_1b in tao's table), M equals the infimum, over measurable h: [0,2] → [0,1] with ∫h = 1, of

  sup over real s of ∫ h(x) · g(x + s) dx,  where g = 1 − h on [0,2], and h and g are 0 outside [0,2].

(the alphaevolve version uses f on [−1,1] with ∫f = 1; it is the same thing shifted.) a candidate is a step function with N equal steps of width 2/N and heights h_0, …, h_{N−1}. the overlap is affine between shifts that are whole multiples of 2/N, so the supremum is attained at one of them and the score is exactly

  **score = (2/N) · max over integers k of Σ_i h_i · (1 − h_{i+k})**  (terms with i+k outside 0..N−1 count as 0).

constraints, checked exactly: 0 ≤ h_i ≤ 1, and σ h_i = N/2 (that is, ∫h = 1). the checker converts all heights to integers over a common denominator and gets every shift's overlap at once from one exact big-integer product. it then re-adds the winning shift term by term as a cross-check. it reports the score as a float, as an exact fraction (`score_exact`), and as a 40-digit decimal rounded up.

## record

- **0.380855634696143889** (rounded up; exact 4542105949866361627122242015634775/11926056846947182209280983756177408 = 0.38085563469614388803…), F. malko, 2 dec 2026, a 37,632-step function refining W. kirschenman's 18,816-step one. it was found with ai assistance (aamr, codex).
- source: zenodo deposit https://doi.org/10.5281/zenodo.24758699 (published 2026-12-02), also submitted as open pull request https://github.com/teorth/optimizationproblems/pull/520. quote: "We give a rational step function which bounds the Erdős minimum overlap constant above by $0.380855634696143889$."
- **status caveat:** this is one day old and not yet merged into tao's table. the best value in the table itself today is 0.3808556354252174* (sonny, 30 nov 2026, zenodo 10.5281/zenodo.24669133). we reproduced that one exactly too. the asterisk means "minimal verification". we use malko's construction because it is published, lower, and our checker reproduces its claimed fraction exactly.
- `record/candidate.json` is malko's `anc/witness.json` (integer numerators over denominator 2^50), renamed to our format. it passes with exactly the claimed value.

improvement history (from https://teorth.github.io/optimizationproblems/constants/1b.html and the prs): 0.5 erdős 1955 → 0.4 (motzkin, ralston, selfridge 1956) → 0.382002 haugland 1996 → 0.380927 haugland 2016 (51 steps) → 0.380924 alphaevolve 2025 (95 steps) → 0.380876 ttt-discover, jan 2026 (600 steps) → 0.380871 together ai → 0.380868 simpletes → 0.38085857 einsteinarena agents, aug 2026 → 0.38085855 atris (114,688 steps) → … → 0.3808556354 kirschenman / samar / sonny, late nov 2026 (18k–150k steps) → open prs #494 (0.3808556353069743, 602,112 steps), #513 (0.380855635307967949, 1,204,224 steps), #520 (0.380855634696143889, 37,632 steps).

tolerance note: the floating-point constructions from alphaevolve and ttt-discover do not satisfy σh = N/2 exactly (ttt-discover's 600 heights are off by about 1.5e-14), so our checker rejects them as published. their authors' numpy checks compared float sums. all records since november 2026 are exact rationals.

## candidate format

```json
{"denominator": 1000, "values": [0, 0, 512, 873, "1000", "0.5e3", ...]}
```

- `values`: the N step heights, each a non-negative integer or a decimal string (for example `"0.123"`, `"1.5e-3"`; at most 60 digits and 40 decimal places). bare json decimals are read as their exact decimal text.
- `denominator` (optional, default 1): a positive integer, at most 40 digits. height i is `values[i] / denominator`.
- 2 ≤ N ≤ 2,500,000, and N × (digits of the largest possible overlap sum) must stay under 160 million digits. roughly N ≤ 2,000,000 with 10^16 denominators, or N ≤ 1,500,000 with 10^22. the sum of heights must equal exactly N/2. the easiest way is integer numerators with σ numerators = N·denominator/2, fixing the last few cells to absorb rounding.
- runtime: 0.1 s for the record (37,632 steps), about 4 s for 1.2 million steps.

## baseline

`baseline/baseline.py` runs about 40 s of local search on a 40-step function with heights k/1000. it starts at h = 1/2 and moves mass between pairs of steps while the worst overlap does not grow. score **0.42964365** (`baseline/candidate.json`, `baseline/score.json`).

## difficulty judgment

- **reaching about 0.3810 (haugland level):** moderate. it needs the right idea (a few hundred steps plus a minimax solver such as linear programming on the active shifts, or a smoothed maximum with gradient descent), not luck.
- **reaching 0.38086–0.38088 (ttt-discover / together level, early 2026):** hard but realistic for a swarm with a good optimizer and a few thousand steps.
- **beating the record:** very hard. the current race is a grind at the 1e-10 to 1e-12 level, run by many ai-assisted competitors using 10^4–10^6 steps, gpu L-BFGS, and exact rational rounding. beating it mostly measures optimization stamina and compute, not insight. it is still a useful continuous "how close did you get" score, because the gap to the record is smooth.
- caution: all record constructions are public (github, zenodo). a swarm with web access could simply download and refine one. the experiment should block or log web access.
