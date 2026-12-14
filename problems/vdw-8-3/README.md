# van der waerden number W(8, 3) (lower bound)

**goal:** maximize N.

## the problem in plain english

paint the numbers 1, 2, 3, …, N using 8 colors so that no three evenly spaced numbers (like 4, 9, 14) all get the same color. how far can you go? van der waerden proved in 1927 that you always get stuck eventually. exactly where is known only for a few small cases. score = N.

## why it's interesting

van der waerden numbers are a classic of ramsey theory, where some order is unavoidable. exact values are known only for tiny cases, and with 8 colors the best known coloring reaches 522 (mouhib, november 2026, found by local search). that's newer than the models' training data.

## exact definition and score

a string of N colors from 0–7 for the integers 1..N, with no a, a+d, a+2d (d ≥ 1) all the same color. **score = N.**

## record

**522**. see `record.json`. `record/candidate.json` is the published certificate with letters a–h mapped to 0–7.

## candidate format

```json
{"colors": "0123..."}
```

## baseline

random greedy coloring of 1, 2, 3, …: see `baseline/score.json`.
