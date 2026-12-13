# Constant-weight code A(23, 6, 10)

**Goal:** maximize the number of words.

## The problem in plain English

Pick as many 23-bit words as possible, each with exactly ten 1s, so that any two differ in at least 6 places. Codes like this let a receiver tell messages apart even when a couple of bits get flipped. Score = number of words.

## Why it's interesting

Andries Brouwer's tables of best known codes are a standard reference in coding theory. This entry moved three times in 2026: 2969 → 2979 (Lysenstøen, July 2026) → 2992 → 3008 (Moshe Milshtein). Large computer searches are still pushing it. The best upper bound is 7521, so the true answer is wide open.

## Exact definition and score

Binary strings of length 23 with exactly ten 1s, pairwise Hamming distance ≥ 6 (for equal-weight words, that means they share at most seven 1-positions). **score = number of words.**

## Record

**3008** (Brouwer's table, entry "3008^Mi – 7521", checked 2026-12-04). See `record.json`. `record/candidate.json` is Brouwer's hex file converted to bit strings.

## Candidate format

```json
{"words": ["11111111110000000000000", ...]}
```

## Baseline

Random greedy over shuffled words: **1836** (`baseline/`). The textbook Graham–Sloane construction gives 2167.
