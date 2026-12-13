# Covering design C(15,6,4): fewest 6-number tickets covering every 4 of 15 numbers

**Goal: minimize.** Score = number of blocks. Record to beat: **117** (Claus Friis, 2003). Proven lower bound: **93**.

## The problem in plain English

You have 15 favourite lottery numbers, and every ticket lists 6 numbers. How few tickets do you need so that, whichever 4 of your 15 numbers get drawn, at least one ticket has all 4 of them on it? In math terms, find as few 6-element subsets ("blocks") of {1,...,15} as possible such that every 4-element subset lies inside at least one block. That smallest number is called C(15,6,4).

## Record and source

- **Record: 117 blocks**, contributed by Claus Friis on 2003-09-14. The repository does not say what method he used. Earlier entries were 134 (1996 paper) and 118 ("Covering constructed by Bluskov and Hamalainen", 1997).
- **Lower bound: 93**, the repository's `low_bd` for this entry. That is a wide gap: nobody knows whether the true answer is near 93 or near 117.
- **Sources (checked 2026-12-02):**
  - La Jolla Covering Repository (Dan Gordon). The live site (ljcr.dmgordon.org) was shut down in August 2026. Gordon's page https://dmgordon.org/covering-designs/ points to the frozen archive on Zenodo, https://zenodo.org/records/24119701 (version 1.2.1, published 2026-11-10; it covers everything up to the March 2026 freeze). Its `coverdata.json` entry is saved in `record/ljcr_coverdata_entry.json`: `"C(15,6,4)": {"size": 117, "low_bd": 93, "imps": [["117", "", "Claus Friis", "2003-09-14 00:00:00"], ["118", "Covering constructed by Bluskov and Hamalainen", "", "1997-01-24 00:00:00"], ["134", "", "JCD article", "1996-11-14 17:08:00"]]}`
  - Gordon's page says Giovanni Acerbi's https://coveringrepository.com now has newer improvements. Its full (v,k,t) table, `https://coveringrepository.com/download_archive_vkt.aspx` (downloaded 2026-12-02), still lists 117 (line saved in `record/coveringrepository_vkt_line.txt`: `15 06 04 04 _ 117`). That site's own block lists need a paid subscription, so the record blocks come from the Zenodo archive.
- **Record construction:** the 117 blocks from the Zenodo `covers.json` are in `record/ljcr_covers_C15_6_4_raw.json`. Converted to our format they are `record/candidate.json`. They pass the checker with score 117.

## Candidate format

```json
{"v": 15, "k": 6, "t": 4, "blocks": [[1, 2, 3, 4, 5, 6], ...]}
```

- `v`, `k`, `t` must be exactly 15, 6, 4. No other keys are allowed.
- Each block is a list of 6 different integers from 1 to 15, in any order.
- No two blocks may be the same set.
- Every one of the C(15,4) = 1,365 four-number subsets must lie inside some block.

`python3 check.py candidate.json` prints `{"valid": ..., "score": <number of blocks>, "reason": ...}`. It uses only the standard library, finishes in well under a second, and rejects malformed input (wrong sizes, out-of-range or repeated points, duplicate blocks, non-integers, NaN, files over 5 MB) with a reason.

## Baseline

`baseline/greedy.py` keeps adding whichever 6-set covers the most still-uncovered 4-sets until everything is covered. It is deterministic and takes under a second: **145 blocks** (`baseline/candidate.json`), 24% more than the record.

## Difficulty: medium

- Greedy is clearly beaten, and a decent local search gets close. As a rough check, we ran a generic simulated annealing program in C on one core. It finds about 121 blocks in a minute and 120 in a 5-minute run. At 119 it still leaves 4 four-sets uncovered, and at 117 or 118 it leaves about 10.
- So plain local search lands about 3% above the record. Matching 117 needs a better-engineered search or a structural idea, and 116 would be a new record. The record has stood since 2003, so beating it is probably hard. The wide gap to the lower bound means it is not known to be impossible.
- Expected spread of outcomes: 145 (naive) → about 120 (basic local search) → 117 (matches the record) → 116 or less (new record). That gives a useful gradient for comparing setups.
- Note: this problem has the same ticket size and guarantee as `covering-16-6-4` (one fewer number). Ideas transfer between them, so if both are in a study, run them as separate problems and don't show agents one while they work on the other.
