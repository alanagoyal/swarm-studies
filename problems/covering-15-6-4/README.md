# covering design C(15,6,4): fewest 6-number tickets covering every 4 of 15 numbers

**goal: minimize.** score = number of blocks. record to beat: **117** (claus friis, 2003). proven lower bound: **93**.

## the problem in plain english

you have 15 favorite lottery numbers, and every ticket lists 6 numbers. how few tickets do you need so that, whichever 4 of your 15 numbers get drawn, at least one ticket has all 4 of them on it? in math terms, find as few 6-element subsets ("blocks") of {1,...,15} as possible such that every 4-element subset lies inside at least one block. that smallest number is called C(15,6,4).

## record and source

- **record: 117 blocks**, contributed by claus friis on 2003-09-14. the repository does not say what method he used. earlier entries were 134 (1996 paper) and 118 ("Covering constructed by Bluskov and Hamalainen", 1997).
- **lower bound: 93**, the repository's `low_bd` for this entry. that is a wide gap: nobody knows whether the true answer is near 93 or near 117.
- **sources (checked 2026-12-02):**
  - la jolla covering repository (dan gordon). the live site (ljcr.dmgordon.org) was shut down in august 2026. gordon's page https://dmgordon.org/covering-designs/ points to the frozen archive on zenodo, https://zenodo.org/records/24119701 (version 1.2.1, published 2026-11-10; it covers everything up to the march 2026 freeze). its `coverdata.json` entry is saved in `record/ljcr_coverdata_entry.json`: `"C(15,6,4)": {"size": 117, "low_bd": 93, "imps": [["117", "", "Claus Friis", "2003-09-14 00:00:00"], ["118", "Covering constructed by Bluskov and Hamalainen", "", "1997-01-24 00:00:00"], ["134", "", "JCD article", "1996-11-14 17:08:00"]]}`
  - gordon's page says giovanni acerbi's https://coveringrepository.com now has newer improvements. its full (v,k,t) table, `https://coveringrepository.com/download_archive_vkt.aspx` (downloaded 2026-12-02), still lists 117 (line saved in `record/coveringrepository_vkt_line.txt`: `15 06 04 04 _ 117`). that site's own block lists need a paid subscription, so the record blocks come from the zenodo archive.
- **record construction:** the 117 blocks from the zenodo `covers.json` are in `record/ljcr_covers_C15_6_4_raw.json`. converted to our format they are `record/candidate.json`. they pass the checker with score 117.

## candidate format

```json
{"v": 15, "k": 6, "t": 4, "blocks": [[1, 2, 3, 4, 5, 6], ...]}
```

- `v`, `k`, `t` must be exactly 15, 6, 4. no other keys are allowed.
- each block is a list of 6 different integers from 1 to 15, in any order.
- no two blocks may be the same set.
- every one of the C(15,4) = 1,365 four-number subsets must lie inside some block.

`python3 check.py candidate.json` prints `{"valid": ..., "score": <number of blocks>, "reason": ...}`. it uses only the standard library, finishes in well under a second, and rejects malformed input (wrong sizes, out-of-range or repeated points, duplicate blocks, non-integers, nan, files over 5 MB) with a reason.

## baseline

`baseline/greedy.py` keeps adding whichever 6-set covers the most still-uncovered 4-sets until everything is covered. it is deterministic and takes under a second: **145 blocks** (`baseline/candidate.json`), 24% more than the record.

## difficulty: medium

- greedy is clearly beaten, and a decent local search gets close. as a rough check, we ran a generic simulated annealing program in C on one core. it finds about 121 blocks in a minute and 120 in a 5-minute run. at 119 it still leaves 4 four-sets uncovered, and at 117 or 118 it leaves about 10.
- so plain local search lands about 3% above the record. matching 117 needs a better-engineered search or a structural idea, and 116 would be a new record. the record has stood since 2003, so beating it is probably hard. the wide gap to the lower bound means it is not known to be impossible.
- expected spread of outcomes: 145 (naive) → about 120 (basic local search) → 117 (matches the record) → 116 or less (new record). that gives a useful gradient for comparing setups.
- note: this problem has the same ticket size and guarantee as `covering-16-6-4` (one fewer number). ideas transfer between them, so if both are in a study, run them as separate problems and don't show agents one while they work on the other.
