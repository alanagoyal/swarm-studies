# Schur number S(6): split 1..N into 6 sum-free groups

**Goal:** maximize N.

## The problem in plain English

Put the whole numbers 1, 2, 3, ..., N into 6 groups so that no group contains two numbers together with their sum. For example, if 3 and 5 are in a group, 8 can't be; and if 4 is in a group, 8 can't be, because 4 + 4 = 8. How large can N be?

## Why it's interesting

Schur proved in 1916 that for any number of groups this eventually becomes impossible. It was one of the first results of Ramsey theory, and he used it to study Fermat's Last Theorem mod p. The exact values are known only up to 5 groups: S(5) = 160, settled in 2017 by Heule with a 2-petabyte SAT proof. For 6 groups only lower bounds are known. The question also appears on Erdős's problem list (#483).

## Record

- **537**, Zhiyang Chen, Ligeng Zhu & Fan Long, "A new lower bound for the sixth Schur number: S(6) ≥ 537", arXiv:2610.31362 (22 Oct 2026, preprint): "We give an explicit partition of $\{1,\ldots,537\}$ into six sum-free sets, establishing $S(6)\ge 537$. This improves the lower bound 536 of Fredricksen and Sweet (2000)."
- **The record changed recently.** The long-quoted value 536 (Fredricksen & Sweet, *Electron. J. Combin.* 7 (2000) #R32) stood for 26 years and was beaten by one in October 2026. OEIS A030126 was updated on Oct 23 2026 ("a(6) >= 538"; that sequence counts S(n) + 1).
- The new bound is a preprint, not yet peer reviewed, but it does not need trust: the partition is explicit and our checker verifies it.
- `record/certificate.col`: the authors' certificate, from https://github.com/jeffchen006/Schur-Number-6 (header `537 6`, then colours 0-5 for 1..537). `record/candidate.json` is that file converted with `record/convert.py`. It passes `check.py` with score 537 and matches the partition printed in the paper exactly.

## Candidate format

```json
{"parts": [[1, 5, 12, ...], [2, 6, 7, ...], ...]}
```

At most 6 lists of positive integers. Together they must contain every integer from 1 to N exactly once; score = N. No part may contain a, b and a + b, and a = b counts (x and 2x can't share a part). Integers must be JSON integers; `1.0`, `"1"` and `true` are rejected. The check uses bitsets and runs in about 0.02 s.

## Baseline

`baseline/baseline.py` colours 1, 2, 3, ... in order, putting each number in a random allowed group and stopping when stuck. The best of about 560,000 random runs in 50 s (seed 0) reaches **N = 131** (`baseline/candidate.json`). First-fit, always choosing the lowest allowed group, gives 63. A textbook recursion (S(k+1) ≥ 3·S(k) + 1, starting from S(1) = 1) gives 364 without any search.

## Difficulty judgment

- **95% of record (511):** plausible but demanding. It needs the known structural tricks: symmetric ("palindromic") partitions, where x and N + 1 - x share a group, groups that are sum-free mod N + 1, and backtracking or SAT-style search inside that structure. Fredricksen and Sweet reached 536 this way in 2000. Without those ideas, teams will stall in the low hundreds.
- **Beating 537:** hard. The record just moved by one after a SAT-solver search with heavy structural constraints, and the authors list 131 different 537-partitions but no 538. Still possible, and a 538 would be a genuine new result.
- Caution: the partitions are public (paper and GitHub). The experiment should block or log web access.
