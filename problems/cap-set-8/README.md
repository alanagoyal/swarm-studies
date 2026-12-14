# cap set in dimension 8: most points with no three in a line

**goal:** maximize the number of vectors.

## the problem in plain english

take every string of 8 digits that uses only 0, 1 and 2 (there are 3^8 = 6,561 of them). choose as many as you can so that no three chosen strings x, y, z "line up": three strings line up when, in every position, their digits add up to a multiple of 3. (for each position, that means the three digits are all the same or all different, like the card game set.) score = how many strings you chose.

## why it's interesting

cap sets are a famous problem in combinatorics, popularized by the card game set. in 2016 ellenberg and gijswijt proved that cap sets must be exponentially smaller than the whole space, a celebrated short proof. in 2023 google deepmind's funsearch (an llm writing programs, *nature* 2024) found a 512-point cap in dimension 8, beating the previous best of 496. it was one of the first new math results credited to an llm-driven search.

## record

- **512**, romera-paredes et al. (funsearch), 2023, *nature* 625, 468-475 (2024).
- source quote, from https://github.com/google-deepmind/funsearch/blob/main/cap_set/cap_set.ipynb: "This function discovered by FunSearch results in a cap set of size $512$ in $n = 8$ dimensions, thus improving upon the previously known best construction (which had size $496$)."
- still the best known: M. holden, "Large caps in F_3^9 and F_3^11", arxiv:2611.19543 (nov 2026), lists 512 as the current bound for dimension 8 in its table 1. it improves dimensions 9 and 11 only, and its new caps are built from copies of the funsearch 512-cap. x-evolve (arxiv:2508.07932, 2025) also only matched 512.
- `record/n8_size512.txt`: the 512 vectors from the funsearch repo. `record/candidate.json` is that file converted with `record/convert.py`. it passes `check.py` with score 512, and a separate brute-force check agrees.

## candidate format

```json
{"vectors": ["01220110", "21000122", "..."]}
```

each vector is a string of exactly 8 characters from `0`, `1`, `2`. no duplicates. score = number of vectors. the checker inserts vectors one at a time and tracks every point that would complete a line, so it runs in about 0.03 s for 512 vectors.

## baseline

`baseline/baseline.py` (greedy: shuffle all points and add each one unless it completes a line; best of about 1,700 random orders in 50 s, seed 0) reaches **274** (`baseline/candidate.json`). lexicographic greedy gives 256, which is just the {0,1}^8 cube.

## difficulty judgment

- **95% of record (487):** plausible for a team that knows or rediscovers the classical constructions (products of smaller caps; the calderbank-fishburn 236-cap in dimension 7; edel-bierbrauer recursive constructions). simple products give 448-472 (for example 2 × 236 = 472), and the pre-funsearch best was 496. random or greedy search alone stalls near 275.
- **beating 512:** unlikely but not impossible. 512 has stood for three years against funsearch follow-ups (x-evolve, alphaevolve-style systems), and the true maximum is unknown.
- caution: the 512 cap is public on github, and its generating program is printed in the nature paper. the experiment should block or log web access.
