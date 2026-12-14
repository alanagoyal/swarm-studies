# snake-in-the-box, dimension 9: longest path that never touches itself

**goal:** maximize the number of edges.

## the problem in plain english

the corners of a 9-dimensional cube are the 512 strings of 9 bits; two corners are joined by an edge when they differ in exactly one bit. walk along edges for as long as you can, but your "snake" may never come back next to itself. apart from the corner just before and just after, no corner on the path may be one bit-flip away from another corner on the path. score = number of steps (edges).

## why it's interesting

the problem comes from error-detecting codes (kautz, 1958) and is a classic benchmark for search algorithms. dimension 8 is solved (98, proven by exhaustive search), so dimension 9 is the smallest case where the true answer is unknown. its record sat at 190 for 14 years, until a 2026 caltech team found 191 using a mix of search and machine learning.

## record

- **191 edges**, orland, fagan, tarquini, passaro, manko, heyes, gruen, butbaia, tan & gukov, "New Snake-in-the-Box Records via Snakepit Surgery and Learned Construction", arxiv:2607.15270. version 1 was posted july 16, 2026, under the title "A Census of New Snake-in-the-Box Records"; version 3 is dated sep 30, 2026. it is a preprint.
- quote (abstract): "We find a length-191 snake in dimension $n=9$, the lowest dimension where the maximum is unknown, improving the previous record of 190 that had stood for 14 years."
- the previous record was 190 (wynn, 2012). the 191 also appears in tom ace's record table (https://minortriad.com/snake/, entry sn9, citing this paper) and on wikipedia.
- `record/record_snakes_dim9_191.csv`: the 131 inequivalent 191-edge snakes from the authors' dataset (https://github.com/Math-AI-Caltech/Snake-in-the-Box, `record_snakes.csv.zip`, rows with n = 9). `record/candidate.json` is row 0, converted with `record/convert.py`. all 131 snakes pass `check.py` with score exactly 191. so does minortriad's sn9 sequence (`record/sn9_transitions_minortriad.txt`), and a brute-force check agrees.

## upper bound

none is known that comes anywhere near 191; the maximum for dimension 9 is open.
- the 2026 paper calls n = 9 "the lowest dimension where the maximum is unknown."
- a november 2026 integer-programming paper (kunt, koch & park, arxiv:2611.25268) says optimality is proven "only for instances up to dimension 8."
- the published general upper bounds (douglas 1969, deimer 1985, solov'eva 1987, snevily 1994, zémor 1997, lukito & van zanten 2001) are formulas of the form "about 2^(n-1) times (1 minus a small term)". none gives a dimension-9 number close to 191, and i found no source quoting a specific proven bound for n = 9. the trivial bound is 511 edges (512 corners).

## candidate format

```json
{"path": ["000000000", "000000001", "000000011", "..."]}
```

a list of corners, each a 9-character string of `0`/`1`. consecutive corners must differ in exactly one bit. no corner may repeat, and non-consecutive corners must differ in at least two bits. score = len(path) - 1. the check takes about 0.02 s. the logic is the same as `snake-in-box-8/check.py`, with dim = 9.

## baseline

`baseline/baseline.py` (random self-avoiding snake walks from `000000000`; best of about 300,000 walks in 50 s, seed 0) reaches **128 edges** (`baseline/candidate.json`, `baseline/score.json`).

## difficulty judgment

- **95% of record (182 edges):** plausible for a team that builds a real search (beam search, or extending and splicing good 8-dimensional snakes, whose best length is 98). getting to 188-190 took years of specialized work, and in 2026 the caltech team found 1,042 different 190-snakes, so 190 is reachable with strong search.
- **beating 191:** hard but genuinely open. the record moved by only +1 in 2026, after 14 years. nobody knows whether 192 exists, so a 192-snake would be a real new result. compared with dimension 8, this version can produce a record.
- caution: the record snakes are public (github, minortriad.com). the experiment should block or log web access.
