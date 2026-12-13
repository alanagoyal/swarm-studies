# Shannon capacity of the 7-cycle: 5-letter words

**Goal:** maximize the number of words.

## The problem in plain English

A noisy keyboard has 7 keys in a circle, and pressing a key sometimes types its neighbour instead. Two 5-letter words can be confused if every letter could have been mistyped into the other's. Pick as many 5-letter words as possible with no two confusable. Score = number of words. This measures how much information a noisy channel can carry without error, an idea of Claude Shannon's from 1956.

## Why it's interesting

Shannon capacity is a famous open problem in information theory. It's known exactly for the 5-cycle (Lovász, 1979) but not for the 7-cycle. The best 5-letter set, 367 words (Polak and Schrijver, 2019), has stood for 7 years. The best upper bound for 5 letters is 392, and Charles O'Neill's November 2026 AI work checked that bound in Lean.

## Exact definition and score

Words in {0..6}^5. Two different words clash if in every position their digits are equal or differ by 1 mod 7. The chosen words must not clash. **score = number of words.**

## Record

**367** (Polak and Schrijver, arXiv:1808.07438). See `record.json`.

## Candidate format

```json
{"words": ["02020", "02112", ...]}
```

## Baseline

Random greedy: **251** (`baseline/`). Multiplying known small sets gives 330.
