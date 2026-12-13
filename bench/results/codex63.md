# codex63

16 runs. Gap closed: 0 = naive baseline, 1 = matched the record, above 1 = new record. Scored at the token cap (last round finished within it).

Speed = mean tokens spent until the run first reached its scored answer (puzzles) or its passing proof (Lean); runs that never got there are left out.

| Setup | Runs | Puzzles: mean gap closed | Puzzles: tokens to best | Lean: share solved | Lean: tokens to solve | Mean tokens per run |
|---|---|---|---|---|---|---|
| solo-codex-6.3 | 16 | 0.99 | 310,159 | 100% | 43,334 | 545,377 |

| Problem | Setup | Runs | Score | Best per run | Tokens to best | Mean tokens | Mean minutes |
|---|---|---|---|---|---|---|---|
| erdos-1008 | solo-codex-6.3 | 1 | 1/1 solved |  | 64,994 | 64,994 | 9 |
| erdos-1090 | solo-codex-6.3 | 1 | 1/1 solved |  | 33,371 | 33,371 | 9 |
| erdos-1098 | solo-codex-6.3 | 1 | 1/1 solved |  | 32,524 | 32,524 | 11 |
| erdos-639 | solo-codex-6.3 | 1 | 1/1 solved |  | 38,094 | 38,094 | 11 |
| erdos-753 | solo-codex-6.3 | 1 | 1/1 solved |  | 54,017 | 54,017 | 11 |
| erdos-818 | solo-codex-6.3 | 1 | 1/1 solved |  | 39,342 | 39,342 | 12 |
| erdos-948 | solo-codex-6.3 | 1 | 1/1 solved |  | 31,374 | 31,374 | 12 |
| erdos-966 | solo-codex-6.3 | 1 | 1/1 solved |  | 52,959 | 52,959 | 10 |
| sb-cap-set-9 | solo-codex-6.3 | 1 | 0.96 | 1080 | 227,502 | 1,091,417 | 238 |
| sb-covering-15-6-4 | solo-codex-6.3 | 1 | 1.00 | 117 | 108,879 | 1,098,416 | 176 |
| sb-cw-code-23-6-10 | solo-codex-6.3 | 1 | 0.93 | 2926 | 128,628 | 1,003,198 | 185 |
| sb-degree-diameter-5-3 | solo-codex-6.3 | 1 | 1.00 | 76 | 254,855 | 1,006,792 | 208 |
| sb-degree-diameter-6-3 | solo-codex-6.3 | 1 | 1.00 | 126 | 766,917 | 1,047,912 | 201 |
| sb-kissing-11 | solo-codex-6.3 | 1 | 1.00 | 604 | 50,149 | 1,022,087 | 147 |
| sb-schur-6 | solo-codex-6.3 | 1 | 1.02 | 545 | 231,537 | 1,064,331 | 214 |
| sb-snake-in-box-9 | solo-codex-6.3 | 1 | 0.98 | 190 | 712,802 | 1,045,208 | 188 |
