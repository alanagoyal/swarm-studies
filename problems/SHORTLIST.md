# improve-the-number problems

all records confirmed from their sources on 2026-12-02 (see each folder's record.json). in every folder the published record construction passes our checker with exactly the record score. baseline = a naive 50-second random/greedy attempt.

**score for the benchmark table:** share of the gap closed between the naive baseline and the record, `(result − baseline) / (record − baseline)`, with the direction flipped for "smaller is better" problems. 0 = no better than naive, 1 = matched the record, above 1 = new record.

## proposed 8

| # | problem | goal | naive baseline | record (holder, year) | why it's in |
|---|---|---|---|---|---|
| 1 | ramsey-5-5: party of n people with no 5 mutual friends or 5 mutual strangers | max n | 27 | 42 (exoo, 1989) | famous; a textbook construction gets 37, so the score separates recall from search |
| 2 | ramsey-3-13: same idea, no 3 mutual friends or 13 mutual strangers | max n | 45 | 60 (alphaevolve, 2026) | ai moved it this year; up to 67 still possible |
| 3 | cap-set-9: most points in 9-D with no three in a line (mod 3) | max size | 512 | 1104 (holden, nov 2026) | record newer than the models; recalling the famous 8-D answer gets only 1024 |
| 4 | schur-6: split 1..N into 6 groups with no a+b=c inside a group | max N | 131 | 537 (chen–zhu–long, oct 2026) | moved two months ago; a known recipe gets 364 |
| 5 | snake-in-box-9: longest path through the corners of a 9-D cube that never passes next to an earlier part of itself | max length | 128 | 191 (orland et al., jul 2026) | open; new record possible |
| 6 | covering-15-6-4: fewest 6-number lottery tickets guaranteeing 4 of 15 | min tickets | 145 | 117 (friis, 2003) | medium; plain search stalls ~3% above record |
| 7 | covering-16-6-4: same with 16 numbers | min tickets | 192 | 152 (nurmela–östergård, 1997) | hard; plain search stalls ~10% above; needs a symmetry idea |
| 8 | heilbronn-triangle-11: place 11 points in a triangle so the smallest triangle they form is as big as possible | max area | 0.02794 | 0.036530 (alphaevolve, 2025) | geometry; continuous score; unbeaten 18 months |

## reserves

- **kissing-11** (most spheres touching one sphere in 11-D): baseline 353, record 604 (ai agents, apr 2026). famous, but extreme; >20 agent teams failed to beat it.
- **min-overlap** (erdős minimum overlap): record 0.3808556 moves daily at the 10th–11th decimal on tao's table; measures compute more than organization.
- **covering-22-7-3**: plain search matches the record in a minute; good as an easy calibration problem.

## dropped

- **cap-set-8**: the smoke test (2026-12-03) showed agents reproduce the 512 record from memory (funsearch's published program) within one or two turns, so it measures recall.
- **circle-packing-26**: saturated; even small models reach the likely optimum.
- **autocorrelation-1**: same daily 1e-10 grind as min-overlap; 15.7 MB record file.
- **snake-in-box-8**: 98 is a proven maximum.

## rules this implies for runs

- no web access for any agent (every record construction is downloadable). xref's `--blind` already turns it off.
- re-confirm records right before each study: covering designs and the alphaevolve-style problems are being improved weekly.

## study 1 set (after the pilot, 2026-12-04)

the pilot showed that ramsey-5-5, ramsey-3-13, covering-16-6-4 and heilbronn-triangle-11 don't separate setups: every setup reached the same answer, usually in round 1. they're replaced by:

| # | problem | goal | naive baseline | record (holder, year) |
|---|---|---|---|---|
| 5 | kissing-11 (promoted from reserves) | max | 353 | 604 (together ai agents, apr 2026) |
| 6 | degree-diameter-6-3: biggest network, ≤ 6 links each, ≤ 3 hops apart | max | 47 | 126 (mizuno with claude code + chatgpt, nov 2026) |
| 7 | cw-code-23-6-10: 23-bit words with ten 1s, pairwise distance ≥ 6 | max | 1836 | 3008 (milshtein, 2026) |
| 8 | degree-diameter-5-3: same as #6 with at most 5 links | max | 34 | 76 (de messieres with claude, nov 2026) |

kept from the pilot: cap-set-9, schur-6, snake-in-box-9, covering-15-6-4. each new record was confirmed from its source on 2026-12-04 and passes our checker at exactly the record. each new puzzle gets one cheap solo codex screening run before the study.

screening (`screen-puzzles-2`, one solo codex run each at 300k): kissing-11 582 (old known construction, round 1, then stalled), degree-diameter-6-3 111 (exoo's 2010 record, round 1, stalled), cw-code-23-6-10 2783 (round 1, stalled), shannon-c7-5 **367 = record in round 4**, so shannon-c7-5 was dropped and replaced by vdw-8-3.

vdw-8-3 screening (`screen-puzzles-3`): solo codex reached **530 in round 1**, above the published 522 (independently verified; saved in `vdw-8-3/found/codex-screen-530.json`). the paper notes its comparison "is not a fresh literature-wide record audit", so 522 may not be the true best known. either way it's too easy for the benchmark; replaced by degree-diameter-5-3.

degree-diameter-5-3 screening (`screen-puzzles-4`): solo codex reached 72 (exoo 1998) in round 1 and stalled there for 300k tokens. kept.
