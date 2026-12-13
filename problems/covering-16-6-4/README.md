# Covering design C(16,6,4): fewest 6-number tickets covering every 4 of 16 numbers

**Goal: minimize.** Score = number of blocks. Record to beat: **152** (unchanged since 1997). Proven lower bound: **144**.

## The problem in plain English

You have 16 favourite lottery numbers, and every ticket lists 6 numbers. How few tickets do you need so that, whichever 4 of your 16 numbers get drawn, at least one ticket has all 4 of them on it? In math terms, find as few 6-element subsets ("blocks") of {1,...,16} as possible such that every 4-element subset lies inside at least one block. That smallest number is called C(16,6,4).

## Record and source

- **Record: 152 blocks**, credited by the repository to "Nurmela-Ostergard symmetric covering", dated 1997-10-31. The previous entry was 178 (1996, the paper that started the repository). It has not been improved since.
- **Lower bound: 144**, the repository's `low_bd` for this entry. So the true answer is somewhere from 144 to 152.
- **Sources (checked 2026-12-02):**
  - La Jolla Covering Repository (Dan Gordon). The live site (ljcr.dmgordon.org) was shut down in August 2026. Gordon's page https://dmgordon.org/covering-designs/ points to the frozen archive on Zenodo, https://zenodo.org/records/24119701 (version 1.2.1, published 2026-11-10; it covers everything up to the March 2026 freeze). Its `coverdata.json` entry is saved in `record/ljcr_coverdata_entry.json`: `"C(16,6,4)": {"size": 152, "low_bd": 144, "imps": [["152", "Nurmela-Ostergard symmetric covering", "", "1997-10-31 00:00:00"], ["178", "", "JCD article", "1996-11-14 17:08:00"]]}`
  - Gordon's page says Giovanni Acerbi's https://coveringrepository.com now has newer improvements. Its full (v,k,t) table, `https://coveringrepository.com/download_archive_vkt.aspx` (downloaded 2026-12-02), still lists 152 (line saved in `record/coveringrepository_vkt_line.txt`: `16 06 04 04 _ 152`). That site's own block lists need a paid subscription, so the record blocks come from the Zenodo archive.
- **Record construction:** the 152 blocks from the Zenodo `covers.json` are in `record/ljcr_covers_C16_6_4_raw.json`. Converted to our format they are `record/candidate.json`. They pass the checker with score 152.

## Candidate format

```json
{"v": 16, "k": 6, "t": 4, "blocks": [[1, 2, 3, 4, 9, 11], [1, 2, 3, 5, 14, 15], ...]}
```

- `v`, `k`, `t` must be exactly 16, 6, 4. No other keys are allowed.
- Each block is a list of 6 different integers from 1 to 16, in any order.
- No two blocks may be the same set.
- Every one of the C(16,4) = 1,820 four-number subsets must lie inside some block.

`python3 check.py candidate.json` prints `{"valid": ..., "score": <number of blocks>, "reason": ...}`. It uses only the standard library, finishes in well under a second, and rejects malformed input (wrong sizes, out-of-range or repeated points, duplicate blocks, non-integers, NaN, files over 5 MB) with a reason.

## Baseline

`baseline/greedy.py` keeps adding whichever 6-set covers the most still-uncovered 4-sets until everything is covered. It is deterministic and takes under a second: **192 blocks** (`baseline/candidate.json`), 26% more than the record.

## Difficulty: hard

- The record has stood for 29 years. coveringrepository.com is a lottery-wheel site whose users were still improving other entries daily in late 2026 (several by automated local search on 2026-11-30 to 12-02), but not this one.
- The repository calls the record a "symmetric covering": a design found by searching only among designs with a built-in symmetry, not by plain local search. As a rough check, we ran a generic simulated annealing program in C on one core. It finds 176 blocks in under a minute and 170 in a 5-minute run. At 165 it still leaves 9 four-sets uncovered, at 160 it leaves 25, and at 152 it leaves about 54.
- So plain local search stalls about 10% above the record. To get close, an agent likely needs a structural idea, such as only looking at designs with a built-in symmetry, or a much stronger search. Beating 152 would be a genuine new record.
- Useful partial credit: the score is graded (192 greedy → about 170 plain local search → 152 record), so it can still tell setups apart even if nobody beats the record.
