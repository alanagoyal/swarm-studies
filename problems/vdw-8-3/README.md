# Van der Waerden number W(8, 3) (lower bound)

**Goal:** maximize N.

## The problem in plain English

Paint the numbers 1, 2, 3, …, N using 8 colours so that no three evenly spaced numbers (like 4, 9, 14) all get the same colour. How far can you go? Van der Waerden proved in 1927 that you always get stuck eventually. Exactly where is known only for a few small cases. Score = N.

## Why it's interesting

Van der Waerden numbers are a classic of Ramsey theory, where some order is unavoidable. Exact values are known only for tiny cases, and with 8 colours the best known colouring reaches 522 (Mouhib, November 2026, found by local search). That's newer than the models' training data.

## Exact definition and score

A string of N colours from 0–7 for the integers 1..N, with no a, a+d, a+2d (d ≥ 1) all the same colour. **score = N.**

## Record

**522**. See `record.json`. `record/candidate.json` is the published certificate with letters a–h mapped to 0–7.

## Candidate format

```json
{"colors": "0123..."}
```

## Baseline

Random greedy colouring of 1, 2, 3, …: see `baseline/score.json`.
