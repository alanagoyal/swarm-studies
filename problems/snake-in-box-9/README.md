# Snake-in-the-box, dimension 9: longest path that never touches itself

**Goal:** maximize the number of edges.

## The problem in plain English

The corners of a 9-dimensional cube are the 512 strings of 9 bits; two corners are joined by an edge when they differ in exactly one bit. Walk along edges for as long as you can, but your "snake" may never come back next to itself. Apart from the corner just before and just after, no corner on the path may be one bit-flip away from another corner on the path. Score = number of steps (edges).

## Why it's interesting

The problem comes from error-detecting codes (Kautz, 1958) and is a classic benchmark for search algorithms. Dimension 8 is solved (98, proven by exhaustive search), so dimension 9 is the smallest case where the true answer is unknown. Its record sat at 190 for 14 years, until a 2026 Caltech team found 191 using a mix of search and machine learning.

## Record

- **191 edges**, Orland, Fagan, Tarquini, Passaro, Manko, Heyes, Gruen, Butbaia, Tan & Gukov, "New Snake-in-the-Box Records via Snakepit Surgery and Learned Construction", arXiv:2607.15270. Version 1 was posted July 16, 2026, under the title "A Census of New Snake-in-the-Box Records"; version 3 is dated Sep 30, 2026. It is a preprint.
- Quote (abstract): "We find a length-191 snake in dimension $n=9$, the lowest dimension where the maximum is unknown, improving the previous record of 190 that had stood for 14 years."
- The previous record was 190 (Wynn, 2012). The 191 also appears in Tom Ace's record table (https://minortriad.com/snake/, entry sn9, citing this paper) and on Wikipedia.
- `record/record_snakes_dim9_191.csv`: the 131 inequivalent 191-edge snakes from the authors' dataset (https://github.com/Math-AI-Caltech/Snake-in-the-Box, `record_snakes.csv.zip`, rows with n = 9). `record/candidate.json` is row 0, converted with `record/convert.py`. All 131 snakes pass `check.py` with score exactly 191. So does minortriad's sn9 sequence (`record/sn9_transitions_minortriad.txt`), and a brute-force check agrees.

## Upper bound

None is known that comes anywhere near 191; the maximum for dimension 9 is open.
- The 2026 paper calls n = 9 "the lowest dimension where the maximum is unknown."
- A November 2026 integer-programming paper (Kunt, Koch & Park, arXiv:2611.25268) says optimality is proven "only for instances up to dimension 8."
- The published general upper bounds (Douglas 1969, Deimer 1985, Solov'eva 1987, Snevily 1994, Zémor 1997, Lukito & van Zanten 2001) are formulas of the form "about 2^(n-1) times (1 minus a small term)". None gives a dimension-9 number close to 191, and I found no source quoting a specific proven bound for n = 9. The trivial bound is 511 edges (512 corners).

## Candidate format

```json
{"path": ["000000000", "000000001", "000000011", "..."]}
```

A list of corners, each a 9-character string of `0`/`1`. Consecutive corners must differ in exactly one bit. No corner may repeat, and non-consecutive corners must differ in at least two bits. Score = len(path) - 1. The check takes about 0.02 s. The logic is the same as `snake-in-box-8/check.py`, with DIM = 9.

## Baseline

`baseline/baseline.py` (random self-avoiding snake walks from `000000000`; best of about 300,000 walks in 50 s, seed 0) reaches **128 edges** (`baseline/candidate.json`, `baseline/score.json`).

## Difficulty judgment

- **95% of record (182 edges):** plausible for a team that builds a real search (beam search, or extending and splicing good 8-dimensional snakes, whose best length is 98). Getting to 188-190 took years of specialized work, and in 2026 the Caltech team found 1,042 different 190-snakes, so 190 is reachable with strong search.
- **Beating 191:** hard but genuinely open. The record moved by only +1 in 2026, after 14 years. Nobody knows whether 192 exists, so a 192-snake would be a real new result. Compared with dimension 8, this version can produce a record.
- Caution: the record snakes are public (GitHub, minortriad.com). The experiment should block or log web access.
