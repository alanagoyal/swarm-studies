# covering design C(16,6,4): fewest 6-number tickets covering every 4 of 16 numbers

**goal: minimize.** score = number of blocks. record to beat: **152** (unchanged since 1997). proven lower bound: **144**.

## the problem in plain english

you have 16 favorite lottery numbers, and every ticket lists 6 numbers. how few tickets do you need so that, whichever 4 of your 16 numbers get drawn, at least one ticket has all 4 of them on it? in math terms, find as few 6-element subsets ("blocks") of {1,...,16} as possible such that every 4-element subset lies inside at least one block. that smallest number is called C(16,6,4).

## record and source

- **record: 152 blocks**, credited by the repository to "Nurmela-Ostergard symmetric covering", dated 1997-10-31. the previous entry was 178 (1996, the paper that started the repository). it has not been improved since.
- **lower bound: 144**, the repository's `low_bd` for this entry. so the true answer is somewhere from 144 to 152.
- **sources (checked 2026-12-02):**
  - la jolla covering repository (dan gordon). the live site (ljcr.dmgordon.org) was shut down in august 2026. gordon's page https://dmgordon.org/covering-designs/ points to the frozen archive on zenodo, https://zenodo.org/records/24119701 (version 1.2.1, published 2026-11-10; it covers everything up to the march 2026 freeze). its `coverdata.json` entry is saved in `record/ljcr_coverdata_entry.json`: `"C(16,6,4)": {"size": 152, "low_bd": 144, "imps": [["152", "Nurmela-Ostergard symmetric covering", "", "1997-10-31 00:00:00"], ["178", "", "JCD article", "1996-11-14 17:08:00"]]}`
  - gordon's page says giovanni acerbi's https://coveringrepository.com now has newer improvements. its full (v,k,t) table, `https://coveringrepository.com/download_archive_vkt.aspx` (downloaded 2026-12-02), still lists 152 (line saved in `record/coveringrepository_vkt_line.txt`: `16 06 04 04 _ 152`). that site's own block lists need a paid subscription, so the record blocks come from the zenodo archive.
- **record construction:** the 152 blocks from the zenodo `covers.json` are in `record/ljcr_covers_C16_6_4_raw.json`. converted to our format they are `record/candidate.json`. they pass the checker with score 152.

## candidate format

```json
{"v": 16, "k": 6, "t": 4, "blocks": [[1, 2, 3, 4, 9, 11], [1, 2, 3, 5, 14, 15], ...]}
```

- `v`, `k`, `t` must be exactly 16, 6, 4. no other keys are allowed.
- each block is a list of 6 different integers from 1 to 16, in any order.
- no two blocks may be the same set.
- every one of the C(16,4) = 1,820 four-number subsets must lie inside some block.

`python3 check.py candidate.json` prints `{"valid": ..., "score": <number of blocks>, "reason": ...}`. it uses only the standard library, finishes in well under a second, and rejects malformed input (wrong sizes, out-of-range or repeated points, duplicate blocks, non-integers, nan, files over 5 MB) with a reason.

## baseline

`baseline/greedy.py` keeps adding whichever 6-set covers the most still-uncovered 4-sets until everything is covered. it is deterministic and takes under a second: **192 blocks** (`baseline/candidate.json`), 26% more than the record.

## difficulty: hard

- the record has stood for 29 years. coveringrepository.com is a lottery-wheel site whose users were still improving other entries daily in late 2026 (several by automated local search on 2026-11-30 to 12-02), but not this one.
- the repository calls the record a "symmetric covering": a design found by searching only among designs with a built-in symmetry, not by plain local search. as a rough check, we ran a generic simulated annealing program in C on one core. it finds 176 blocks in under a minute and 170 in a 5-minute run. at 165 it still leaves 9 four-sets uncovered, at 160 it leaves 25, and at 152 it leaves about 54.
- so plain local search stalls about 10% above the record. to get close, an agent likely needs a structural idea, such as only looking at designs with a built-in symmetry, or a much stronger search. beating 152 would be a genuine new record.
- useful partial credit: the score is graded (192 greedy → about 170 plain local search → 152 record), so it can still tell setups apart even if nobody beats the record.
