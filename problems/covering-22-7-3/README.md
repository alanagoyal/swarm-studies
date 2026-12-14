# covering design C(22,7,3): fewest 7-number tickets covering every 3 of 22 numbers

**goal: minimize.** score = number of blocks. record to beat: **59** (jan de heer, 2005). proven lower bound: **54**. matching 59 is easy for a good local search; this is a calibration problem.

## the problem in plain english

you have 22 favorite lottery numbers, and every ticket lists 7 numbers. how few tickets do you need so that, whichever 3 of your 22 numbers get drawn, at least one ticket has all 3 of them on it? in math terms, find as few 7-element subsets ("blocks") of {1,...,22} as possible such that every 3-element subset lies inside at least one block. that smallest number is called C(22,7,3).

## record and source

- **record: 59 blocks**, contributed by jan de heer on 2005-07-01. the repository does not say what method he used. earlier entries were 71 (1996 paper), then 63, 62 and 60 by roy gourgi in 1997 ("Extraction").
- **lower bound: 54**, the repository's `low_bd` for this entry. so the true answer is somewhere from 54 to 59.
- **sources (checked 2026-12-02):**
  - la jolla covering repository (dan gordon). the live site (ljcr.dmgordon.org) was shut down in august 2026. gordon's page https://dmgordon.org/covering-designs/ points to the frozen archive on zenodo, https://zenodo.org/records/24119701 (version 1.2.1, published 2026-11-10; it covers everything up to the march 2026 freeze). its `coverdata.json` entry is saved in `record/ljcr_coverdata_entry.json`: `"C(22,7,3)": {"size": 59, "low_bd": 54, "imps": [["59", "", "Jan de Heer", "2005-07-01 00:00:00"], ["60", "Extraction", "Roy Gourgi", "1997-11-18 00:00:00"], ...]}`
  - gordon's page says giovanni acerbi's https://coveringrepository.com now has newer improvements. its full (v,k,t) table, `https://coveringrepository.com/download_archive_vkt.aspx` (downloaded 2026-12-02), still lists 59 (line saved in `record/coveringrepository_vkt_line.txt`: `22 07 03 03 _ 59`). that site's own block lists need a paid subscription, so the record blocks come from the zenodo archive.
- **record construction:** the 59 blocks from the zenodo `covers.json` are in `record/ljcr_covers_C22_7_3_raw.json`. converted to our format they are `record/candidate.json`. they pass the checker with score 59.

## candidate format

```json
{"v": 22, "k": 7, "t": 3, "blocks": [[1, 2, 3, 4, 5, 6, 7], ...]}
```

- `v`, `k`, `t` must be exactly 22, 7, 3. no other keys are allowed.
- each block is a list of 7 different integers from 1 to 22, in any order.
- no two blocks may be the same set.
- every one of the C(22,3) = 1,540 three-number subsets must lie inside some block.

`python3 check.py candidate.json` prints `{"valid": ..., "score": <number of blocks>, "reason": ...}`. it uses only the standard library, finishes in well under a second, and rejects malformed input (wrong sizes, out-of-range or repeated points, duplicate blocks, non-integers, nan, files over 5 MB) with a reason.

## baseline

`baseline/greedy.py` keeps adding whichever 7-set covers the most still-uncovered 3-sets until everything is covered. it is deterministic and takes about 4 seconds: **76 blocks** (`baseline/candidate.json`), 29% more than the record.

## difficulty: easier than medium (good for calibration)

- matching the record turned out to be easy for a decent local search. as a rough check, we ran a generic simulated annealing program in C on one core. with slow cooling it found a full 59-block covering in under a minute in 3 out of 3 runs. with faster cooling it gets 61.
- beating it is a different story. at 58 blocks, 5-minute runs still left 3 to 8 three-sets uncovered. the record has stood since 2005, and the gap to the lower bound (54) means nobody knows whether 58 is possible.
- expected spread: 76 (naive) → 59 to 61 (basic local search) → 58 or less (new record, may be impossible). many setups will probably tie at 59. so this problem is better for measuring how fast and cheaply a setup reaches the record (tokens and rounds to 59) than for separating setups by final score.
