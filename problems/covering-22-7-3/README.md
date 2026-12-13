# Covering design C(22,7,3): fewest 7-number tickets covering every 3 of 22 numbers

**Goal: minimize.** Score = number of blocks. Record to beat: **59** (Jan de Heer, 2005). Proven lower bound: **54**. Matching 59 is easy for a good local search; this is a calibration problem.

## The problem in plain English

You have 22 favourite lottery numbers, and every ticket lists 7 numbers. How few tickets do you need so that, whichever 3 of your 22 numbers get drawn, at least one ticket has all 3 of them on it? In math terms, find as few 7-element subsets ("blocks") of {1,...,22} as possible such that every 3-element subset lies inside at least one block. That smallest number is called C(22,7,3).

## Record and source

- **Record: 59 blocks**, contributed by Jan de Heer on 2005-07-01. The repository does not say what method he used. Earlier entries were 71 (1996 paper), then 63, 62 and 60 by Roy Gourgi in 1997 ("Extraction").
- **Lower bound: 54**, the repository's `low_bd` for this entry. So the true answer is somewhere from 54 to 59.
- **Sources (checked 2026-12-02):**
  - La Jolla Covering Repository (Dan Gordon). The live site (ljcr.dmgordon.org) was shut down in August 2026. Gordon's page https://dmgordon.org/covering-designs/ points to the frozen archive on Zenodo, https://zenodo.org/records/24119701 (version 1.2.1, published 2026-11-10; it covers everything up to the March 2026 freeze). Its `coverdata.json` entry is saved in `record/ljcr_coverdata_entry.json`: `"C(22,7,3)": {"size": 59, "low_bd": 54, "imps": [["59", "", "Jan de Heer", "2005-07-01 00:00:00"], ["60", "Extraction", "Roy Gourgi", "1997-11-18 00:00:00"], ...]}`
  - Gordon's page says Giovanni Acerbi's https://coveringrepository.com now has newer improvements. Its full (v,k,t) table, `https://coveringrepository.com/download_archive_vkt.aspx` (downloaded 2026-12-02), still lists 59 (line saved in `record/coveringrepository_vkt_line.txt`: `22 07 03 03 _ 59`). That site's own block lists need a paid subscription, so the record blocks come from the Zenodo archive.
- **Record construction:** the 59 blocks from the Zenodo `covers.json` are in `record/ljcr_covers_C22_7_3_raw.json`. Converted to our format they are `record/candidate.json`. They pass the checker with score 59.

## Candidate format

```json
{"v": 22, "k": 7, "t": 3, "blocks": [[1, 2, 3, 4, 5, 6, 7], ...]}
```

- `v`, `k`, `t` must be exactly 22, 7, 3. No other keys are allowed.
- Each block is a list of 7 different integers from 1 to 22, in any order.
- No two blocks may be the same set.
- Every one of the C(22,3) = 1,540 three-number subsets must lie inside some block.

`python3 check.py candidate.json` prints `{"valid": ..., "score": <number of blocks>, "reason": ...}`. It uses only the standard library, finishes in well under a second, and rejects malformed input (wrong sizes, out-of-range or repeated points, duplicate blocks, non-integers, NaN, files over 5 MB) with a reason.

## Baseline

`baseline/greedy.py` keeps adding whichever 7-set covers the most still-uncovered 3-sets until everything is covered. It is deterministic and takes about 4 seconds: **76 blocks** (`baseline/candidate.json`), 29% more than the record.

## Difficulty: easier than medium (good for calibration)

- Matching the record turned out to be easy for a decent local search. As a rough check, we ran a generic simulated annealing program in C on one core. With slow cooling it found a full 59-block covering in under a minute in 3 out of 3 runs. With faster cooling it gets 61.
- Beating it is a different story. At 58 blocks, 5-minute runs still left 3 to 8 three-sets uncovered. The record has stood since 2005, and the gap to the lower bound (54) means nobody knows whether 58 is possible.
- Expected spread: 76 (naive) → 59 to 61 (basic local search) → 58 or less (new record, may be impossible). Many setups will probably tie at 59. So this problem is better for measuring how fast and cheaply a setup reaches the record (tokens and rounds to 59) than for separating setups by final score.
