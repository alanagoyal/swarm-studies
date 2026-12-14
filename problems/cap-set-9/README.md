# cap set in dimension 9: most points with no three in a line

**goal:** maximize the number of vectors. this replaces `cap-set-8`, where agents just reproduced the published 512 construction from memory.

## the problem in plain english

take every string of 9 digits that uses only 0, 1 and 2 (there are 3^9 = 19,683 of them). choose as many as you can so that no three chosen strings "line up": three strings line up when, in every position, their digits add up to a multiple of 3 (all the same or all different, like the card game set). score = how many strings you chose.

## why it's interesting

cap sets are a famous problem in combinatorics, popularized by the card game set. the 2016 ellenberg–gijswijt proof that they must be exponentially small is celebrated. best-known sizes are exact only up to dimension 6. in dimension 8, google deepmind's funsearch found 512 in 2023. dimension 9's record moved in november 2026 using a construction built around that 512-cap.

## record

- **1104**, matt holden, "Large caps in F_3^9 and F_3^11", arxiv:2611.19543. the paper is dated 8 november 2026 and was posted 14 november 2026 (v1, the only version). it is a preprint.
- quote (abstract): "We construct sets of $1104$ points in $\mathbb{F}_3^9$ and $5744$ points in $\mathbb{F}_3^{11}$, each containing no three distinct collinear points."
- the previous bound was 1082, from doubling the 541-cap of bierbrauer–edel (per the paper's table 1). searches of arxiv and the web on 2026-12-03 found nothing larger. a nov 2026 paper on cap-set growth rates (arxiv:2611.30110) is asymptotic only.
- **how it's built:** three parallel layers of sizes 512 + 80 + 512. both 512 layers are copies (up to a linear change of coordinates) of the funsearch dimension-8 cap; the 80 middle points are what beat simple doubling.
- `record/cap1104.csv`: the author's point list, from https://github.com/holdenmatt/capset-constructions (commit b641ba35b2). `record/candidate.json` is that list converted with `record/convert.py`. it passes `check.py` with score exactly 1104, and a brute-force pair check agrees.
- `record/rebuild_from_paper.py` rebuilds the cap independently from the paper's section 2 text (hill 112-caps, the calderbank–fishburn 236-cap, then the "reflection lift"). it produces exactly the same 1104 points.

## candidate format

```json
{"vectors": ["012201101", "210001220", "..."]}
```

each vector is a string of exactly 9 characters from `0`, `1`, `2`. no duplicates. score = number of vectors. the checker inserts vectors one at a time and tracks every point that would complete a line; it takes about 0.07 s for 1104 vectors. it is the `cap-set-8` checker with dim = 9.

## baseline

`baseline/baseline.py` (greedy; 50 s, seed 0) reaches **512** (`baseline/score.json`). that number comes from the lexicographic-order greedy, which just picks the cube {0,1}^9 = 2^9 points. random-order greedy does worse: its best was 494 over about 275 runs in 20 s.

## how much recall gets you (what we want to avoid)

- **doubling the funsearch 512-cap** (put it in layers 0 and 1 of the new coordinate) gives **1024**, which is **92.8%** of the record. we checked that this cap is complete: the 512-cap's pairwise sums cover all of F_3^8, so no point can be added greedily, and 1024 is a dead end.
- **other products of known caps** score lower: 9 × 112 = 1008, 4 × 236 = 944, 20 × 45 = 900.
- **recalling the 1082** needs the specific bierbrauer–edel 541-cap in projective space, which is unlikely to be recalled point by point.
- **recalling holden's construction** itself is the real risk. it is short (about 80 lines to rebuild from the text) and would give the full 1104. it was posted in mid-november 2026, so it is probably newer than the training data of the agents' models, but check this.

so **95% of the record (1049) needs a real idea beyond copying funsearch**, such as filling a middle layer between two copies of a 512-cap.

## difficulty judgment

- **95% of record (1049):** plausible but demanding. it requires going beyond the 1024 recall ceiling, for example by using a middle layer, or by the lift and product ideas from the classical literature (edel, bierbrauer, calderbank–fishburn).
- **beating 1104:** hard but genuinely open. the record moved this november with a fairly elementary idea, and nobody knows how far dimension 9 can go. the search space (19,683 points) is too big for brute force but fine for structured search.
- caution: the record cap is public on github and in the paper. runs must have web access off.
