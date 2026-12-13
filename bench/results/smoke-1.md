# smoke-1

3 runs. Gap closed: 0 = naive baseline, 1 = matched the record, above 1 = new record.

| Setup | Runs | Puzzles: mean gap closed | Lean: share solved | Mean tokens per run |
|---|---|---|---|---|
| independent | 1 | 0.80 | – | 236,906 |
| solo-codex | 1 | 1.00 | – | 150,847 |
| swarm | 1 | 1.00 | – | 159,799 |

| Problem | Setup | Runs | Score | Best per run | Mean tokens | Mean minutes |
|---|---|---|---|---|---|---|
| sb-cap-set-8 | independent | 1 | 0.80 | 464 | 236,906 | 8 |
| sb-cap-set-8 | solo-codex | 1 | 1.00 | 512 | 150,847 | 21 |
| sb-cap-set-8 | swarm | 1 | 1.00 | 512 | 159,799 | 8 |
