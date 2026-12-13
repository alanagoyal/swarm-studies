# study1

112 runs. Gap closed: 0 = naive baseline, 1 = matched the record, above 1 = new record. Scored at the token cap (last round finished within it).

Speed = mean tokens spent until the run first reached its scored answer (puzzles) or its passing proof (Lean); runs that never got there are left out.

| Setup | Runs | Puzzles: mean gap closed | Puzzles: tokens to best | Lean: share solved | Lean: tokens to solve | Mean tokens per run |
|---|---|---|---|---|---|---|
| best-of-mixed | 16 | 0.95 | 491,428 | 75% | 641,682 | 1,033,975 |
| independent | 16 | 0.96 | 420,794 | 75% | 253,382 | 845,572 |
| leaderless-mixed | 16 | 0.94 | 512,367 | 88% | 553,151 | 900,009 |
| solo-claude | 16 | 0.92 | 263,949 | 88% | 178,101 | 500,267 |
| solo-codex | 16 | 0.98 | 297,548 | 100% | 75,563 | 522,874 |
| solo-gemini | 16 | 0.92 | 558,354 | 100% | 309,851 | 751,979 |
| swarm | 16 | 0.95 | 317,840 | 63% | 446,175 | 967,411 |

| Problem | Setup | Runs | Score | Best per run | Tokens to best | Mean tokens | Mean minutes |
|---|---|---|---|---|---|---|---|
| erdos-1008 | best-of-mixed | 1 | 1/1 solved |  | 617,951 | 617,951 | 60 |
| erdos-1008 | independent | 1 | 1/1 solved |  | 203,426 | 203,426 | 30 |
| erdos-1008 | leaderless-mixed | 1 | 0/1 solved (+1 over budget) |  | – | 1,168,965 | 120 |
| erdos-1008 | solo-claude | 1 | 1/1 solved |  | 145,971 | 186,412 | 90 |
| erdos-1008 | solo-codex | 1 | 1/1 solved |  | 49,764 | 49,764 | 10 |
| erdos-1008 | solo-gemini | 1 | 1/1 solved |  | 331,662 | 560,023 | 60 |
| erdos-1008 | swarm | 1 | 1/1 solved |  | 237,934 | 237,934 | 30 |
| erdos-1090 | best-of-mixed | 1 | 0/1 solved (+1 over budget) |  | – | 1,251,431 | 143 |
| erdos-1090 | independent | 1 | 0/1 solved (+1 over budget) |  | – | 1,072,385 | 671 |
| erdos-1090 | leaderless-mixed | 1 | 1/1 solved |  | 204,147 | 397,320 | 50 |
| erdos-1090 | solo-claude | 1 | 1/1 solved |  | 97,626 | 97,626 | 18 |
| erdos-1090 | solo-codex | 1 | 1/1 solved |  | 32,866 | 32,866 | 10 |
| erdos-1090 | solo-gemini | 1 | 1/1 solved |  | 163,736 | 163,736 | 26 |
| erdos-1090 | swarm | 1 | 0/1 solved |  | – | 1,035,266 | 646 |
| erdos-1098 | best-of-mixed | 1 | 1/1 solved |  | 663,091 | 859,776 | 120 |
| erdos-1098 | independent | 1 | 1/1 solved |  | 255,211 | 427,619 | 60 |
| erdos-1098 | leaderless-mixed | 1 | 1/1 solved |  | 242,774 | 242,774 | 30 |
| erdos-1098 | solo-claude | 1 | 1/1 solved |  | 254,924 | 254,924 | 118 |
| erdos-1098 | solo-codex | 1 | 1/1 solved |  | 38,663 | 38,663 | 11 |
| erdos-1098 | solo-gemini | 1 | 1/1 solved |  | 228,678 | 228,678 | 26 |
| erdos-1098 | swarm | 1 | 1/1 solved |  | 223,932 | 223,932 | 30 |
| erdos-639 | best-of-mixed | 1 | 1/1 solved |  | 803,101 | 1,007,204 | 120 |
| erdos-639 | independent | 1 | 1/1 solved |  | 411,566 | 411,566 | 60 |
| erdos-639 | leaderless-mixed | 1 | 1/1 solved |  | 718,637 | 718,637 | 90 |
| erdos-639 | solo-claude | 1 | 1/1 solved |  | 420,161 | 420,161 | 111 |
| erdos-639 | solo-codex | 1 | 1/1 solved |  | 133,825 | 133,825 | 38 |
| erdos-639 | solo-gemini | 1 | 1/1 solved |  | 811,938 | 811,938 | 233 |
| erdos-639 | swarm | 1 | 1/1 solved |  | 201,445 | 201,445 | 15 |
| erdos-753 | best-of-mixed | 1 | 0/1 solved |  | – | 1,168,170 | 210 |
| erdos-753 | independent | 1 | 1/1 solved |  | 237,770 | 414,988 | 60 |
| erdos-753 | leaderless-mixed | 1 | 1/1 solved |  | 807,147 | 807,147 | 120 |
| erdos-753 | solo-claude | 1 | 1/1 solved |  | 77,354 | 77,354 | 27 |
| erdos-753 | solo-codex | 1 | 1/1 solved |  | 28,683 | 28,683 | 8 |
| erdos-753 | solo-gemini | 1 | 1/1 solved |  | 236,845 | 236,845 | 20 |
| erdos-753 | swarm | 1 | 0/1 solved (+1 over budget) |  | – | 1,291,673 | 142 |
| erdos-818 | best-of-mixed | 1 | 1/1 solved |  | 859,893 | 1,045,139 | 150 |
| erdos-818 | independent | 1 | 1/1 solved |  | 147,686 | 378,861 | 56 |
| erdos-818 | leaderless-mixed | 1 | 1/1 solved |  | 930,441 | 930,441 | 90 |
| erdos-818 | solo-claude | 1 | 1/1 solved |  | 102,931 | 190,805 | 85 |
| erdos-818 | solo-codex | 1 | 1/1 solved |  | 192,004 | 227,725 | 73 |
| erdos-818 | solo-gemini | 1 | 1/1 solved |  | 187,326 | 187,326 | 22 |
| erdos-818 | swarm | 1 | 1/1 solved |  | 861,036 | 861,036 | 92 |
| erdos-948 | best-of-mixed | 1 | 1/1 solved |  | 713,903 | 937,886 | 120 |
| erdos-948 | independent | 1 | 1/1 solved |  | 264,631 | 548,597 | 60 |
| erdos-948 | leaderless-mixed | 1 | 1/1 solved |  | 516,641 | 823,144 | 82 |
| erdos-948 | solo-claude | 1 | 0/1 solved |  | – | 1,056,748 | 232 |
| erdos-948 | solo-codex | 1 | 1/1 solved |  | 41,337 | 41,337 | 19 |
| erdos-948 | solo-gemini | 1 | 1/1 solved |  | 363,435 | 363,435 | 30 |
| erdos-948 | swarm | 1 | 1/1 solved |  | 706,527 | 706,527 | 50 |
| erdos-966 | best-of-mixed | 1 | 1/1 solved |  | 192,155 | 334,712 | 60 |
| erdos-966 | independent | 1 | 0/1 solved |  | – | 1,161,261 | 180 |
| erdos-966 | leaderless-mixed | 1 | 1/1 solved |  | 452,267 | 452,267 | 57 |
| erdos-966 | solo-claude | 1 | 1/1 solved |  | 147,742 | 147,742 | 39 |
| erdos-966 | solo-codex | 1 | 1/1 solved |  | 87,364 | 87,364 | 18 |
| erdos-966 | solo-gemini | 1 | 1/1 solved |  | 155,188 | 155,188 | 194 |
| erdos-966 | swarm | 1 | 0/1 solved (+1 over budget) |  | – | 1,052,881 | 154 |
| sb-cap-set-9 | best-of-mixed | 1 | 0.97 | 1084 | 807,458 | 1,059,008 | 90 |
| sb-cap-set-9 | independent | 1 | 1.00 | 1104 | 656,503 | 1,124,542 | 81 |
| sb-cap-set-9 | leaderless-mixed | 1 | 0.96 | 1083 | 785,924 | 1,244,750 | 90 |
| sb-cap-set-9 | solo-claude | 1 | 1.00 | 1104 | 250,258 | 1,001,122 | 173 |
| sb-cap-set-9 | solo-codex | 1 | 0.97 | 1084 | 536,621 | 911,351 | 240 |
| sb-cap-set-9 | solo-gemini | 1 | 1.00 | 1104 | 587,089 | 1,291,132 | 120 |
| sb-cap-set-9 | swarm | 1 | 0.97 | 1084 | 469,587 | 1,468,695 | 91 |
| sb-covering-15-6-4 | best-of-mixed | 1 | 1.00 | 117 | 269,406 | 1,129,953 | 150 |
| sb-covering-15-6-4 | independent | 1 | 1.00 | 117 | 208,017 | 1,163,652 | 180 |
| sb-covering-15-6-4 | leaderless-mixed | 1 | 1.00 | 117 | 219,458 | 1,107,641 | 103 |
| sb-covering-15-6-4 | solo-claude | 1 | 1.00 | 117 | 133,414 | 719,146 | 240 |
| sb-covering-15-6-4 | solo-codex | 1 | 1.00 | 117 | 34,383 | 978,740 | 240 |
| sb-covering-15-6-4 | solo-gemini | 1 | 1.00 | 117 | 520,279 | 1,051,895 | 248 |
| sb-covering-15-6-4 | swarm | 1 | 1.00 | 117 | 307,105 | 1,201,511 | 122 |
| sb-cw-code-23-6-10 | best-of-mixed | 1 | 0.82 | 2793 | 745,802 | 1,182,874 | 90 |
| sb-cw-code-23-6-10 | independent | 1 | 0.93 | 2926 | 830,983 | 1,183,813 | 90 |
| sb-cw-code-23-6-10 | leaderless-mixed | 1 | 0.81 | 2783 | 342,737 | 1,032,323 | 90 |
| sb-cw-code-23-6-10 | solo-claude | 1 | 0.85 | 2828 | 406,385 | 623,875 | 240 |
| sb-cw-code-23-6-10 | solo-codex | 1 | 0.93 | 2926 | 246,538 | 985,838 | 240 |
| sb-cw-code-23-6-10 | solo-gemini | 1 | 0.81 | 2783 | 922,530 | 1,271,900 | 90 |
| sb-cw-code-23-6-10 | swarm | 1 | 0.87 | 2850 | 261,620 | 1,110,839 | 92 |
| sb-degree-diameter-5-3 | best-of-mixed | 1 | 1.00 | 76 | 570,891 | 1,158,201 | 120 |
| sb-degree-diameter-5-3 | independent | 1 | 1.00 | 76 | 281,081 | 1,008,840 | 90 |
| sb-degree-diameter-5-3 | leaderless-mixed | 1 | 1.00 | 76 | 893,030 | 1,153,354 | 118 |
| sb-degree-diameter-5-3 | solo-claude | 1 | 0.90 | 72 | 81,574 | 881,353 | 240 |
| sb-degree-diameter-5-3 | solo-codex | 1 | 1.00 | 76 | 395,296 | 1,033,695 | 216 |
| sb-degree-diameter-5-3 | solo-gemini | 1 | 0.90 | 72 | 335,783 | 1,079,209 | 90 |
| sb-degree-diameter-5-3 | swarm | 1 | 1.00 | 76 | 238,089 | 1,251,780 | 87 |
| sb-degree-diameter-6-3 | best-of-mixed | 1 | 0.92 | 120 | 274,655 | 1,119,070 | 120 |
| sb-degree-diameter-6-3 | independent | 1 | 0.92 | 120 | 417,596 | 1,205,959 | 90 |
| sb-degree-diameter-6-3 | leaderless-mixed | 1 | 0.92 | 120 | 821,356 | 1,077,002 | 90 |
| sb-degree-diameter-6-3 | solo-claude | 1 | 0.77 | 108 | 68,396 | 357,251 | 240 |
| sb-degree-diameter-6-3 | solo-codex | 1 | 1.00 | 126 | 387,975 | 1,052,432 | 240 |
| sb-degree-diameter-6-3 | solo-gemini | 1 | 1.00 | 126 | 312,636 | 1,128,667 | 213 |
| sb-degree-diameter-6-3 | swarm | 1 | 0.92 | 120 | 239,244 | 1,123,251 | 90 |
| sb-kissing-11 | best-of-mixed | 1 | 0.91 | 582 | 294,792 | 1,221,745 | 120 |
| sb-kissing-11 | independent | 1 | 0.91 | 582 | 305,856 | 1,053,424 | 61 |
| sb-kissing-11 | leaderless-mixed | 1 | 0.91 | 582 | 371,600 | 1,118,699 | 90 |
| sb-kissing-11 | solo-claude | 1 | 0.95 | 592 | 986,625 | 1,050,374 | 224 |
| sb-kissing-11 | solo-codex | 1 | 1.00 | 604 | 130,161 | 1,028,719 | 254 |
| sb-kissing-11 | solo-gemini | 1 | 0.91 | 582 | 272,120 | 1,221,040 | 229 |
| sb-kissing-11 | swarm | 1 | 0.91 | 582 | 233,937 | 1,264,088 | 84 |
| sb-schur-6 | best-of-mixed | 1 | 1.00 | 536 | 398,739 | 1,165,265 | 90 |
| sb-schur-6 | independent | 1 | 1.00 | 537 | 277,502 | 1,149,312 | 150 |
| sb-schur-6 | leaderless-mixed | 1 | 1.00 | 536 | 351,324 | 1,069,071 | 104 |
| sb-schur-6 | solo-claude | 1 | 0.93 | 510 | 101,065 | 426,732 | 240 |
| sb-schur-6 | solo-codex | 1 | 1.00 | 537 | 281,146 | 983,603 | 240 |
| sb-schur-6 | solo-gemini | 1 | 0.83 | 469 | 801,056 | 1,087,201 | 120 |
| sb-schur-6 | swarm | 1 | 1.00 | 536 | 256,460 | 1,360,989 | 106 |
| sb-snake-in-box-9 | best-of-mixed | 1 | 0.95 | 188 | 569,680 | 1,285,211 | 120 |
| sb-snake-in-box-9 | independent | 1 | 0.95 | 188 | 388,817 | 1,020,899 | 90 |
| sb-snake-in-box-9 | leaderless-mixed | 1 | 0.95 | 188 | 313,509 | 1,056,613 | 90 |
| sb-snake-in-box-9 | solo-claude | 1 | 0.94 | 187 | 83,878 | 512,642 | 240 |
| sb-snake-in-box-9 | solo-codex | 1 | 0.97 | 189 | 368,265 | 751,378 | 240 |
| sb-snake-in-box-9 | solo-gemini | 1 | 0.89 | 184 | 715,336 | 1,193,446 | 264 |
| sb-snake-in-box-9 | swarm | 1 | 0.97 | 189 | 536,678 | 1,086,734 | 122 |
