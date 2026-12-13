# Cap set in dimension 9: most points with no three in a line

**Goal:** maximize the number of vectors. This replaces `cap-set-8`, where agents just reproduced the published 512 construction from memory.

## The problem in plain English

Take every string of 9 digits that uses only 0, 1 and 2 (there are 3^9 = 19,683 of them). Choose as many as you can so that no three chosen strings "line up": three strings line up when, in every position, their digits add up to a multiple of 3 (all the same or all different, like the card game SET). Score = how many strings you chose.

## Why it's interesting

Cap sets are a famous problem in combinatorics, popularized by the card game SET. The 2016 Ellenberg–Gijswijt proof that they must be exponentially small is celebrated. Best-known sizes are exact only up to dimension 6. In dimension 8, Google DeepMind's FunSearch found 512 in 2023. Dimension 9's record moved in November 2026 using a construction built around that 512-cap.

## Record

- **1104**, Matt Holden, "Large caps in F_3^9 and F_3^11", arXiv:2611.19543. The paper is dated 8 November 2026 and was posted 14 November 2026 (v1, the only version). It is a preprint.
- Quote (abstract): "We construct sets of $1104$ points in $\mathbb{F}_3^9$ and $5744$ points in $\mathbb{F}_3^{11}$, each containing no three distinct collinear points."
- The previous bound was 1082, from doubling the 541-cap of Bierbrauer–Edel (per the paper's Table 1). Searches of arXiv and the web on 2026-12-03 found nothing larger. A Nov 2026 paper on cap-set growth rates (arXiv:2611.30110) is asymptotic only.
- **How it's built:** three parallel layers of sizes 512 + 80 + 512. Both 512 layers are copies (up to a linear change of coordinates) of the FunSearch dimension-8 cap; the 80 middle points are what beat simple doubling.
- `record/cap1104.csv`: the author's point list, from https://github.com/holdenmatt/capset-constructions (commit b641ba35b2). `record/candidate.json` is that list converted with `record/convert.py`. It passes `check.py` with score exactly 1104, and a brute-force pair check agrees.
- `record/rebuild_from_paper.py` rebuilds the cap independently from the paper's Section 2 text (Hill 112-caps, the Calderbank–Fishburn 236-cap, then the "reflection lift"). It produces exactly the same 1104 points.

## Candidate format

```json
{"vectors": ["012201101", "210001220", "..."]}
```

Each vector is a string of exactly 9 characters from `0`, `1`, `2`. No duplicates. Score = number of vectors. The checker inserts vectors one at a time and tracks every point that would complete a line; it takes about 0.07 s for 1104 vectors. It is the `cap-set-8` checker with DIM = 9.

## Baseline

`baseline/baseline.py` (greedy; 50 s, seed 0) reaches **512** (`baseline/score.json`). That number comes from the lexicographic-order greedy, which just picks the cube {0,1}^9 = 2^9 points. Random-order greedy does worse: its best was 494 over about 275 runs in 20 s.

## How much recall gets you (what we want to avoid)

- **Doubling the FunSearch 512-cap** (put it in layers 0 and 1 of the new coordinate) gives **1024**, which is **92.8%** of the record. We checked that this cap is complete: the 512-cap's pairwise sums cover all of F_3^8, so no point can be added greedily, and 1024 is a dead end.
- **Other products of known caps** score lower: 9 × 112 = 1008, 4 × 236 = 944, 20 × 45 = 900.
- **Recalling the 1082** needs the specific Bierbrauer–Edel 541-cap in projective space, which is unlikely to be recalled point by point.
- **Recalling Holden's construction** itself is the real risk. It is short (about 80 lines to rebuild from the text) and would give the full 1104. It was posted in mid-November 2026, so it is probably newer than the training data of the agents' models, but check this.

So **95% of the record (1049) needs a real idea beyond copying FunSearch**, such as filling a middle layer between two copies of a 512-cap.

## Difficulty judgment

- **95% of record (1049):** plausible but demanding. It requires going beyond the 1024 recall ceiling, for example by using a middle layer, or by the lift and product ideas from the classical literature (Edel, Bierbrauer, Calderbank–Fishburn).
- **Beating 1104:** hard but genuinely open. The record moved this November with a fairly elementary idea, and nobody knows how far dimension 9 can go. The search space (19,683 points) is too big for brute force but fine for structured search.
- Caution: the record cap is public on GitHub and in the paper. Runs must have web access off.
