# Time to the result (first pass)

Made by `bench/analysis/speed.py`. Descriptive only: speed wasn't pre-registered, and runs were limited by tokens and a 4-hour cap, not by time.

| Setup | Puzzles: median minutes to the answer that counted | Erdős: median minutes to a proof within budget |
|---|---|---|
| Solo Codex | 69 (n=8) | 13 (n=8) |
| Solo Claude | 56 (n=8) | 59 (n=7) |
| Solo Gemini | 38 (n=8) | 24 (n=8) |
| Protocol team | 18 (n=8) | 21 (n=5) |
| Self-organized team | 20 (n=8) | 56 (n=7) |
| Best of 5 specialists | 17 (n=8) | 28 (n=6) |
| Best of 5 independents | 28 (n=8) | 75 (n=6) |

## Same result, who got there first

Pairs where both setups reached the same puzzle answer, or both proved the same Erdős problem within budget.

| Team | vs | Puzzles: team first–other first | Erdős: team first–other first |
|---|---|---|---|
| Protocol team | Solo Codex | 3–1 | 1–4 |
| Protocol team | Solo Claude | 1–0 | 3–1 |
| Protocol team | Solo Gemini | 1–1 | 3–2 |
| Protocol team | Best of 5 specialists | 1–3 | 3–2 |
| Self-organized team | Solo Codex | 1–1 | 0–7 |
| Self-organized team | Solo Claude | 1–0 | 2–4 |
| Self-organized team | Solo Gemini | 2–1 | 2–5 |
| Self-organized team | Best of 5 independents | 3–3 | 4–1 |
