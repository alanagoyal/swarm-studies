# schur number S(6): split 1..N into 6 sum-free groups

**goal:** maximize N.

## the problem in plain english

put the whole numbers 1, 2, 3, ..., N into 6 groups so that no group contains two numbers together with their sum. for example, if 3 and 5 are in a group, 8 can't be; and if 4 is in a group, 8 can't be, because 4 + 4 = 8. how large can N be?

## why it's interesting

schur proved in 1916 that for any number of groups this eventually becomes impossible. it was one of the first results of ramsey theory, and he used it to study fermat's last theorem mod p. the exact values are known only up to 5 groups: S(5) = 160, settled in 2017 by heule with a 2-petabyte sat proof. for 6 groups only lower bounds are known. the question also appears on erdős's problem list (#483).

## record

- **537**, zhiyang chen, ligeng zhu & fan long, "A new lower bound for the sixth Schur number: S(6) ≥ 537", arxiv:2610.31362 (22 oct 2026, preprint): "We give an explicit partition of $\{1,\ldots,537\}$ into six sum-free sets, establishing $S(6)\ge 537$. This improves the lower bound 536 of Fredricksen and Sweet (2000)."
- **the record changed recently.** the long-quoted value 536 (fredricksen & sweet, *electron. j. combin.* 7 (2000) #R32) stood for 26 years and was beaten by one in october 2026. oeis A030126 was updated on oct 23 2026 ("a(6) >= 538"; that sequence counts S(n) + 1).
- the new bound is a preprint, not yet peer reviewed, but it does not need trust: the partition is explicit and our checker verifies it.
- `record/certificate.col`: the authors' certificate, from https://github.com/jeffchen006/Schur-Number-6 (header `537 6`, then colors 0-5 for 1..537). `record/candidate.json` is that file converted with `record/convert.py`. it passes `check.py` with score 537 and matches the partition printed in the paper exactly.

## candidate format

```json
{"parts": [[1, 5, 12, ...], [2, 6, 7, ...], ...]}
```

at most 6 lists of positive integers. together they must contain every integer from 1 to N exactly once; score = N. no part may contain a, b and a + b, and a = b counts (x and 2x can't share a part). integers must be json integers; `1.0`, `"1"` and `true` are rejected. the check uses bitsets and runs in about 0.02 s.

## baseline

`baseline/baseline.py` colors 1, 2, 3, ... in order, putting each number in a random allowed group and stopping when stuck. the best of about 560,000 random runs in 50 s (seed 0) reaches **N = 131** (`baseline/candidate.json`). first-fit, always choosing the lowest allowed group, gives 63. a textbook recursion (S(k+1) ≥ 3·S(k) + 1, starting from S(1) = 1) gives 364 without any search.

## difficulty judgment

- **95% of record (511):** plausible but demanding. it needs the known structural tricks: symmetric ("palindromic") partitions, where x and N + 1 - x share a group, groups that are sum-free mod N + 1, and backtracking or sat-style search inside that structure. fredricksen and sweet reached 536 this way in 2000. without those ideas, teams will stall in the low hundreds.
- **beating 537:** hard. the record just moved by one after a sat-solver search with heavy structural constraints, and the authors list 131 different 537-partitions but no 538. still possible, and a 538 would be a genuine new result.
- caution: the partitions are public (paper and github). the experiment should block or log web access.
