# shannon capacity of the 7-cycle: 5-letter words

**goal:** maximize the number of words.

## the problem in plain english

a noisy keyboard has 7 keys in a circle, and pressing a key sometimes types its neighbor instead. two 5-letter words can be confused if every letter could have been mistyped into the other's. pick as many 5-letter words as possible with no two confusable. score = number of words. this measures how much information a noisy channel can carry without error, an idea of claude shannon's from 1956.

## why it's interesting

shannon capacity is a famous open problem in information theory. it's known exactly for the 5-cycle (lovász, 1979) but not for the 7-cycle. the best 5-letter set, 367 words (polak and schrijver, 2019), has stood for 7 years. the best upper bound for 5 letters is 392, and charles o'neill's november 2026 ai work checked that bound in lean.

## exact definition and score

words in {0..6}^5. two different words clash if in every position their digits are equal or differ by 1 mod 7. the chosen words must not clash. **score = number of words.**

## record

**367** (polak and schrijver, arxiv:1808.07438). see `record.json`.

## candidate format

```json
{"words": ["02020", "02112", ...]}
```

## baseline

random greedy: **251** (`baseline/`). multiplying known small sets gives 330.
