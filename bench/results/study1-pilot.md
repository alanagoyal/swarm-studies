# study1-pilot

64 runs. Gap closed: 0 = naive baseline, 1 = matched the record, above 1 = new record. Scored at the token cap (last round finished within it).

Speed = mean tokens spent until the run first reached its scored answer (puzzles) or its passing proof (Lean); runs that never got there are left out.

| Setup | Runs | Puzzles: mean gap closed | Puzzles: tokens to best | Lean: share solved | Lean: tokens to solve | Mean tokens per run |
|---|---|---|---|---|---|---|
| independent | 16 | 0.93 | 199,163 | 63% | 266,329 | 336,051 |
| solo-claude | 16 | 0.92 | 91,065 | 50% | 179,611 | 224,111 |
| solo-codex | 16 | 0.95 | 79,816 | 25% | 240,328 | 307,277 |
| swarm | 16 | 0.90 | 200,554 | 38% | 300,510 | 355,631 |

| Problem | Setup | Runs | Score | Best per run | Tokens to best | Mean tokens | Mean minutes |
|---|---|---|---|---|---|---|---|
| erdos-1008 | independent | 1 | 1/1 solved |  | 239,595 | 239,595 | 27 |
| erdos-1008 | solo-claude | 1 | 1/1 solved |  | 217,185 | 217,185 | 90 |
| erdos-1008 | solo-codex | 1 | 0/1 solved |  | – | 324,125 | 33 |
| erdos-1008 | swarm | 1 | 0/1 solved |  | – | 319,922 | 29 |
| erdos-1090 | independent | 1 | 1/1 solved |  | 120,584 | 120,584 | 17 |
| erdos-1090 | solo-claude | 1 | 1/1 solved |  | 100,910 | 100,910 | 49 |
| erdos-1090 | solo-codex | 1 | 0/1 solved |  | – | 331,193 | 39 |
| erdos-1090 | swarm | 1 | 1/1 solved |  | 287,192 | 287,192 | 27 |
| erdos-1098 | independent | 1 | 0/1 solved |  | – | 351,179 | 60 |
| erdos-1098 | solo-claude | 1 | 1/1 solved |  | 193,501 | 193,501 | 70 |
| erdos-1098 | solo-codex | 1 | 0/1 solved |  | – | 318,691 | 35 |
| erdos-1098 | swarm | 1 | 0/1 solved |  | – | 484,599 | 52 |
| erdos-484 | independent | 1 | 1/1 solved |  | 445,879 | 445,879 | 50 |
| erdos-484 | solo-claude | 1 | 1/1 solved |  | 206,849 | 206,849 | 55 |
| erdos-484 | solo-codex | 1 | 1/1 solved |  | 176,707 | 176,707 | 22 |
| erdos-484 | swarm | 1 | 1/1 solved |  | 244,894 | 244,894 | 20 |
| erdos-639 | independent | 1 | 1/1 solved |  | 270,955 | 270,955 | 25 |
| erdos-639 | solo-claude | 1 | 0/1 solved |  | – | 265,064 | 90 |
| erdos-639 | solo-codex | 1 | 0/1 solved |  | – | 333,416 | 32 |
| erdos-639 | swarm | 1 | 1/1 solved |  | 369,444 | 369,444 | 26 |
| erdos-818 | independent | 1 | 1/1 solved |  | 254,632 | 254,632 | 34 |
| erdos-818 | solo-claude | 1 | 0/1 solved |  | – | 171,219 | 90 |
| erdos-818 | solo-codex | 1 | 0/1 solved |  | – | 317,289 | 45 |
| erdos-818 | swarm | 1 | 0/1 solved |  | – | 310,112 | 25 |
| erdos-948 | independent | 1 | 0/1 solved |  | – | 303,180 | 35 |
| erdos-948 | solo-claude | 1 | 0/1 solved |  | – | 306,756 | 62 |
| erdos-948 | solo-codex | 1 | 1/1 solved |  | 303,948 | 303,948 | 51 |
| erdos-948 | swarm | 1 | 0/1 solved |  | – | 401,570 | 61 |
| erdos-966 | independent | 1 | 0/1 solved |  | – | 308,976 | 72 |
| erdos-966 | solo-claude | 1 | 0/1 solved |  | – | 50,455 | 38 |
| erdos-966 | solo-codex | 1 | 0/1 solved |  | – | 302,344 | 39 |
| erdos-966 | swarm | 1 | 0/1 solved |  | – | 308,653 | 62 |
| sb-cap-set-9 | independent | 1 | 0.92 | 1056 | 160,385 | 411,632 | 32 |
| sb-cap-set-9 | solo-claude | 1 | 1.00 | 1104 | 133,746 | 312,240 | 63 |
| sb-cap-set-9 | solo-codex | 1 | 0.96 | 1080 | 80,256 | 314,839 | 44 |
| sb-cap-set-9 | swarm | 1 | 0.95 | 1076 | 151,530 | 491,566 | 27 |
| sb-covering-15-6-4 | independent | 1 | 1.00 | 117 | 114,788 | 302,855 | 60 |
| sb-covering-15-6-4 | solo-claude | 1 | 0.71 | 125 | 82,923 | 89,784 | 90 |
| sb-covering-15-6-4 | solo-codex | 1 | 1.00 | 117 | 42,007 | 322,051 | 38 |
| sb-covering-15-6-4 | swarm | 1 | 0.89 | 120 | 167,183 | 328,733 | 38 |
| sb-covering-16-6-4 | independent | 1 | 1.00 | 152 | 200,095 | 335,092 | 40 |
| sb-covering-16-6-4 | solo-claude | 1 | 1.00 | 152 | 39,577 | 159,116 | 90 |
| sb-covering-16-6-4 | solo-codex | 1 | 1.00 | 152 | 30,234 | 303,931 | 37 |
| sb-covering-16-6-4 | swarm | 1 | 1.00 | 152 | 157,818 | 305,075 | 36 |
| sb-heilbronn-triangle-11 | independent | 1 | 1.00 | 0.03652988988003022 | 167,552 | 417,858 | 60 |
| sb-heilbronn-triangle-11 | solo-claude | 1 | 1.00 | 0.03652988988003022 | 46,722 | 301,565 | 58 |
| sb-heilbronn-triangle-11 | solo-codex | 1 | 1.00 | 0.03652988988003022 | 57,146 | 308,125 | 27 |
| sb-heilbronn-triangle-11 | swarm | 1 | 1.00 | 0.03652988988003022 | 174,930 | 303,690 | 28 |
| sb-ramsey-3-13 | independent | 1 | 0.87 | 58 | 228,992 | 435,179 | 38 |
| sb-ramsey-3-13 | solo-claude | 1 | 0.87 | 58 | 100,030 | 300,083 | 60 |
| sb-ramsey-3-13 | solo-codex | 1 | 0.87 | 58 | 61,937 | 318,750 | 39 |
| sb-ramsey-3-13 | swarm | 1 | 0.87 | 58 | 173,122 | 365,064 | 34 |
| sb-ramsey-5-5 | independent | 1 | 1.00 | 42 | 131,639 | 399,524 | 49 |
| sb-ramsey-5-5 | solo-claude | 1 | 1.00 | 42 | 25,422 | 310,632 | 38 |
| sb-ramsey-5-5 | solo-codex | 1 | 1.00 | 42 | 80,957 | 317,176 | 33 |
| sb-ramsey-5-5 | swarm | 1 | 1.00 | 42 | 191,403 | 320,295 | 25 |
| sb-schur-6 | independent | 1 | 0.88 | 490 | 381,634 | 381,634 | 20 |
| sb-schur-6 | solo-claude | 1 | 0.90 | 496 | 200,047 | 300,066 | 60 |
| sb-schur-6 | solo-codex | 1 | 0.88 | 487 | 85,768 | 310,741 | 35 |
| sb-schur-6 | swarm | 1 | 0.74 | 432 | 370,220 | 370,220 | 20 |
| sb-snake-in-box-9 | independent | 1 | 0.81 | 179 | 208,216 | 398,054 | 36 |
| sb-snake-in-box-9 | solo-claude | 1 | 0.87 | 183 | 100,054 | 300,345 | 79 |
| sb-snake-in-box-9 | solo-codex | 1 | 0.92 | 186 | 200,224 | 313,108 | 46 |
| sb-snake-in-box-9 | swarm | 1 | 0.71 | 173 | 218,227 | 479,063 | 33 |
