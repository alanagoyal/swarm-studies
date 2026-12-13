# Cap set in dimension 8: most points with no three in a line

**Goal:** maximize the number of vectors.

## The problem in plain English

Take every string of 8 digits that uses only 0, 1 and 2 (there are 3^8 = 6,561 of them). Choose as many as you can so that no three chosen strings x, y, z "line up": three strings line up when, in every position, their digits add up to a multiple of 3. (For each position, that means the three digits are all the same or all different, like the card game SET.) Score = how many strings you chose.

## Why it's interesting

Cap sets are a famous problem in combinatorics, popularized by the card game SET. In 2016 Ellenberg and Gijswijt proved that cap sets must be exponentially smaller than the whole space, a celebrated short proof. In 2023 Google DeepMind's FunSearch (an LLM writing programs, *Nature* 2024) found a 512-point cap in dimension 8, beating the previous best of 496. It was one of the first new math results credited to an LLM-driven search.

## Record

- **512**, Romera-Paredes et al. (FunSearch), 2023, *Nature* 625, 468-475 (2024).
- Source quote, from https://github.com/google-deepmind/funsearch/blob/main/cap_set/cap_set.ipynb: "This function discovered by FunSearch results in a cap set of size $512$ in $n = 8$ dimensions, thus improving upon the previously known best construction (which had size $496$)."
- Still the best known: M. Holden, "Large caps in F_3^9 and F_3^11", arXiv:2611.19543 (Nov 2026), lists 512 as the current bound for dimension 8 in its Table 1. It improves dimensions 9 and 11 only, and its new caps are built from copies of the FunSearch 512-cap. X-evolve (arXiv:2508.07932, 2025) also only matched 512.
- `record/n8_size512.txt`: the 512 vectors from the FunSearch repo. `record/candidate.json` is that file converted with `record/convert.py`. It passes `check.py` with score 512, and a separate brute-force check agrees.

## Candidate format

```json
{"vectors": ["01220110", "21000122", "..."]}
```

Each vector is a string of exactly 8 characters from `0`, `1`, `2`. No duplicates. Score = number of vectors. The checker inserts vectors one at a time and tracks every point that would complete a line, so it runs in about 0.03 s for 512 vectors.

## Baseline

`baseline/baseline.py` (greedy: shuffle all points and add each one unless it completes a line; best of about 1,700 random orders in 50 s, seed 0) reaches **274** (`baseline/candidate.json`). Lexicographic greedy gives 256, which is just the {0,1}^8 cube.

## Difficulty judgment

- **95% of record (487):** plausible for a team that knows or rediscovers the classical constructions (products of smaller caps; the Calderbank-Fishburn 236-cap in dimension 7; Edel-Bierbrauer recursive constructions). Simple products give 448-472 (for example 2 × 236 = 472), and the pre-FunSearch best was 496. Random or greedy search alone stalls near 275.
- **Beating 512:** unlikely but not impossible. 512 has stood for three years against FunSearch follow-ups (X-evolve, AlphaEvolve-style systems), and the true maximum is unknown.
- Caution: the 512 cap is public on GitHub, and its generating program is printed in the Nature paper. The experiment should block or log web access.
