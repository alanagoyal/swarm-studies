# Snake-in-the-box, dimension 8: longest path that never touches itself

**Goal:** maximize the number of edges. The known maximum is 98.

## The problem in plain English

The corners of an 8-dimensional cube are the 256 strings of 8 bits; two corners are joined by an edge when they differ in exactly one bit. Walk along edges for as long as you can, but your "snake" may never come back next to itself. Apart from the corner just before and just after, no corner on the path may be one bit-flip away from another corner on the path. Score = number of steps (edges).

## Why it's interesting

The problem comes from error-detecting codes (Kautz, 1958). It has become a classic benchmark for search algorithms, used by genetic algorithms, beam search and SAT. Exact answers are known only up to dimension 8. Dimension 9's record (191) was improved in 2026, and xkcd devoted a comic to the problem in 2025 (#3125).

## Record

- **98 edges**, and 98 is **proven optimal**: no 99-edge snake exists in dimension 8.
- Source: Tom Ace's record table, https://minortriad.com/snake/ ("Snake lengths in dimensions 1‑8 are proven to be maximal."; dimension 8 snake = 98). OEIS A099155 (…, 50, 98) cites Östergård & Pettersson, "Exhaustive Search for Snake-in-the-Box Codes", *Graphs and Combinatorics* 31 (2015) 1019-1028, "[Shows a(8) = 98.]"
- Construction: Carlson & Hougen, GECCO 2010 (found around 2009). The best previously published length was 97.
- `record/sn8_transitions.txt`: the 98-step transition sequence from minortriad.com (each hex digit is the bit flipped at that step). `record/candidate.json` is that sequence converted to corners starting at `00000000` with `record/convert.py`. It passes `check.py` with score 98, and a separate brute-force check agrees.

## Candidate format

```json
{"path": ["00000000", "00000001", "00000011", "..."]}
```

A list of corners, each an 8-character string of `0`/`1`. Consecutive corners must differ in exactly one bit. No corner may repeat, and non-consecutive corners must differ in at least two bits. Score = len(path) - 1. The check takes about 0.01 s.

## Baseline

`baseline/baseline.py` (random self-avoiding snake walks from `00000000`; best of about 950,000 walks in 50 s, seed 0) reaches **76 edges** (`baseline/candidate.json`).

## Difficulty judgment

- **95% of record (93 edges):** plausible for a team that builds a real search (beam search, depth-first search with pruning, or extending good 7-dimensional snakes, whose best length is 50). The 97-98 range took evolutionary search years to reach in the 2000s, but modern tools are much stronger.
- **Beating 98:** impossible; it is a proven maximum. This problem measures how close a team gets to a known ceiling, which is useful for calibration, but it can never produce a new record. Dimension 9 (record 191, improved in 2026; coil record 192) would be the version with an open record and the same checker logic.
- Caution: record snakes are public on minortriad.com. The experiment should block or log web access.
