# constant-weight code A(23, 6, 10)

**goal:** maximize the number of words.

## the problem in plain english

pick as many 23-bit words as possible, each with exactly ten 1s, so that any two differ in at least 6 places. codes like this let a receiver tell messages apart even when a couple of bits get flipped. score = number of words.

## why it's interesting

andries brouwer's tables of best known codes are a standard reference in coding theory. this entry moved three times in 2026: 2969 → 2979 (lysenstøen, july 2026) → 2992 → 3008 (moshe milshtein). large computer searches are still pushing it. the best upper bound is 7521, so the true answer is wide open.

## exact definition and score

binary strings of length 23 with exactly ten 1s, pairwise hamming distance ≥ 6 (for equal-weight words, that means they share at most seven 1-positions). **score = number of words.**

## record

**3008** (brouwer's table, entry "3008^Mi – 7521", checked 2026-12-04). see `record.json`. `record/candidate.json` is brouwer's hex file converted to bit strings.

## candidate format

```json
{"words": ["11111111110000000000000", ...]}
```

## baseline

random greedy over shuffled words: **1836** (`baseline/`). the textbook graham–sloane construction gives 2167.
