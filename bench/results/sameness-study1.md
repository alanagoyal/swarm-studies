# Answer sameness in team runs (first pass, puzzles)

Pre-registered in `PREREG.md` ("Similarity measure (puzzles)", prediction P3). Made by `bench/analysis/sameness.py` from each agent's best valid answer per round (harness `GET /api/runs/<id>/submissions?all=1`).

Per run, round 1 and the last round within the 1M budget: agents with a valid answer, distinct scores among them, share of agent pairs with exactly the same answer, and mean overlap between pairs (shared elements ÷ all elements). Canonical forms: sets of vectors, words, blocks, or edges (graph vertex labels as given, so the same graph relabelled counts as different); a snake is its sequence of corners (overlap uses the corners visited); Schur answers ignore colour names and have no overlap figure; kissing vectors are compared by direction.

## Self-organized team vs Best of 5 independents

| Puzzle | Setup | Rounds | Agents | Distinct scores | Same answer | Overlap |
|---|---|---|---|---|---|---|
| cap-set-9 | Self-organized team | 1 → 2 | 5 → 5 | 2 → 3 | 10% → 0% | 0.13 → 0.03 |
| cap-set-9 | Best of 5 independents | 1 → 2 | 5 → 5 | 4 → 4 | 10% → 10% | 0.13 → 0.13 |
| covering-15-6-4 | Self-organized team | 1 → 3 | 4 → 5 | 1 → 1 | 50% → 60% | 0.50 → 0.60 |
| covering-15-6-4 | Best of 5 independents | 1 → 4 | 5 → 5 | 3 → 3 | 0% → 0% | 0.02 → 0.01 |
| cw-code-23-6-10 | Self-organized team | 1 → 2 | 5 → 5 | 2 → 2 | 10% → 10% | 0.10 → 0.10 |
| cw-code-23-6-10 | Best of 5 independents | 1 → 2 | 5 → 5 | 2 → 3 | 10% → 10% | 0.10 → 0.10 |
| degree-diameter-5-3 | Self-organized team | 1 → 3 | 5 → 5 | 4 → 4 | 0% → 10% | 0.06 → 0.14 |
| degree-diameter-5-3 | Best of 5 independents | 1 → 3 | 5 → 5 | 2 → 3 | 0% → 0% | 0.04 → 0.03 |
| degree-diameter-6-3 | Self-organized team | 1 → 2 | 4 → 4 | 3 → 3 | 0% → 17% | 0.02 → 0.19 |
| degree-diameter-6-3 | Best of 5 independents | 1 → 3 | 5 → 5 | 4 → 3 | 0% → 0% | 0.05 → 0.04 |
| kissing-11 | Self-organized team | 1 → 2 | 5 → 5 | 2 → 2 | 0% → 0% | 0.04 → 0.04 |
| kissing-11 | Best of 5 independents | 1 → 3 | 5 → 5 | 1 → 1 | 0% → 0% | 0.08 → 0.08 |
| schur-6 | Self-organized team | 1 → 4 | 5 → 5 | 4 → 1 | 0% → 100% | – → – |
| schur-6 | Best of 5 independents | 1 → 2 | 5 → 5 | 4 → 4 | 0% → 0% | – → – |
| snake-in-box-9 | Self-organized team | 1 → 2 | 5 → 5 | 5 → 4 | 0% → 10% | 0.22 → 0.30 |
| snake-in-box-9 | Best of 5 independents | 1 → 3 | 5 → 5 | 5 → 4 | 0% → 0% | 0.22 → 0.22 |

Change from round 1 to the last round within budget (overlap, or same-answer share for Schur): answers became more alike in the self-organized team than in best of 5 independents on **5** puzzles, less alike on **2**, and the same on **1**.

## Protocol team vs Best of 5 specialists

| Puzzle | Setup | Rounds | Agents | Distinct scores | Same answer | Overlap |
|---|---|---|---|---|---|---|
| cap-set-9 | Protocol team | 1 → 2 | 5 → 5 | 2 → 2 | 0% → 10% | 0.03 → 0.13 |
| cap-set-9 | Best of 5 specialists | 1 → 2 | 5 → 5 | 3 → 4 | 0% → 0% | 0.03 → 0.04 |
| covering-15-6-4 | Protocol team | 1 → 3 | 4 → 4 | 2 → 2 | 0% → 0% | 0.04 → 0.04 |
| covering-15-6-4 | Best of 5 specialists | 1 → 5 | 5 → 5 | 3 → 2 | 0% → 0% | 0.02 → 0.02 |
| cw-code-23-6-10 | Protocol team | 1 → 2 | 5 → 5 | 2 → 2 | 10% → 10% | 0.11 → 0.11 |
| cw-code-23-6-10 | Best of 5 specialists | 1 → 2 | 5 → 5 | 3 → 3 | 0% → 0% | 0.00 → 0.00 |
| degree-diameter-5-3 | Protocol team | 1 → 3 | 5 → 5 | 4 → 1 | 0% → 60% | 0.05 → 0.61 |
| degree-diameter-5-3 | Best of 5 specialists | 1 → 2 | 5 → 5 | 3 → 3 | 0% → 0% | 0.03 → 0.03 |
| degree-diameter-6-3 | Protocol team | 1 → 2 | 5 → 5 | 4 → 3 | 0% → 0% | 0.03 → 0.04 |
| degree-diameter-6-3 | Best of 5 specialists | 1 → 2 | 5 → 5 | 3 → 4 | 0% → 0% | 0.03 → 0.02 |
| kissing-11 | Protocol team | 1 → 2 | 5 → 5 | 1 → 1 | 0% → 0% | 0.09 → 0.09 |
| kissing-11 | Best of 5 specialists | 1 → 2 | 5 → 5 | 1 → 1 | 0% → 0% | 0.08 → 0.08 |
| schur-6 | Protocol team | 1 → 3 | 5 → 5 | 3 → 1 | 0% → 100% | – → – |
| schur-6 | Best of 5 specialists | 1 → 4 | 5 → 5 | 5 → 5 | 0% → 0% | – → – |
| snake-in-box-9 | Protocol team | 1 → 3 | 5 → 5 | 3 → 4 | 0% → 0% | 0.27 → 0.29 |
| snake-in-box-9 | Best of 5 specialists | 1 → 2 | 5 → 5 | 5 → 4 | 0% → 0% | 0.22 → 0.22 |

Change from round 1 to the last round within budget (overlap, or same-answer share for Schur): answers became more alike in the protocol team than in best of 5 specialists on **7** puzzles, less alike on **0**, and the same on **1**.

