# snake-in-the-box, dimension 8: longest path that never touches itself

**goal:** maximize the number of edges. the known maximum is 98.

## the problem in plain english

the corners of an 8-dimensional cube are the 256 strings of 8 bits; two corners are joined by an edge when they differ in exactly one bit. walk along edges for as long as you can, but your "snake" may never come back next to itself. apart from the corner just before and just after, no corner on the path may be one bit-flip away from another corner on the path. score = number of steps (edges).

## why it's interesting

the problem comes from error-detecting codes (kautz, 1958). it has become a classic benchmark for search algorithms, used by genetic algorithms, beam search and sat. exact answers are known only up to dimension 8. dimension 9's record (191) was improved in 2026, and xkcd devoted a comic to the problem in 2025 (#3125).

## record

- **98 edges**, and 98 is **proven optimal**: no 99-edge snake exists in dimension 8.
- source: tom ace's record table, https://minortriad.com/snake/ ("Snake lengths in dimensions 1‑8 are proven to be maximal."; dimension 8 snake = 98). oeis A099155 (…, 50, 98) cites östergård & pettersson, "Exhaustive Search for Snake-in-the-Box Codes", *graphs and combinatorics* 31 (2015) 1019-1028, "[Shows a(8) = 98.]"
- construction: carlson & hougen, gecco 2010 (found around 2009). the best previously published length was 97.
- `record/sn8_transitions.txt`: the 98-step transition sequence from minortriad.com (each hex digit is the bit flipped at that step). `record/candidate.json` is that sequence converted to corners starting at `00000000` with `record/convert.py`. it passes `check.py` with score 98, and a separate brute-force check agrees.

## candidate format

```json
{"path": ["00000000", "00000001", "00000011", "..."]}
```

a list of corners, each an 8-character string of `0`/`1`. consecutive corners must differ in exactly one bit. no corner may repeat, and non-consecutive corners must differ in at least two bits. score = len(path) - 1. the check takes about 0.01 s.

## baseline

`baseline/baseline.py` (random self-avoiding snake walks from `00000000`; best of about 950,000 walks in 50 s, seed 0) reaches **76 edges** (`baseline/candidate.json`).

## difficulty judgment

- **95% of record (93 edges):** plausible for a team that builds a real search (beam search, depth-first search with pruning, or extending good 7-dimensional snakes, whose best length is 50). the 97-98 range took evolutionary search years to reach in the 2000s, but modern tools are much stronger.
- **beating 98:** impossible; it is a proven maximum. this problem measures how close a team gets to a known ceiling, which is useful for calibration, but it can never produce a new record. dimension 9 (record 191, improved in 2026; coil record 192) would be the version with an open record and the same checker logic.
- caution: record snakes are public on minortriad.com. the experiment should block or log web access.
