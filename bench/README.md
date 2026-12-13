# Reproducing the comparison

Run commands from the repository root. Use Node.js 24 or newer and Python 3.11 or newer. The archived analyses below use only their standard libraries.

## Read the archive

```sh
node bench/verify.ts
node bench/table.ts study1 --archive
node bench/table.ts codex63 --archive
python3 bench/analysis/comparisons.py
python3 bench/analysis/sameness.py
python3 bench/analysis/speed.py
```

The last three commands print [head-to-head results](results/comparisons.md), [answer overlap](results/sameness-study1.md), and [time to the scored answer](results/speed-study1.md). Each has a saved table for comparison. The separate [memory study](results/memory-check.md) covers a subset of early runs and uses NumPy and NetworkX.

The [main snapshot](results/study1.json) contains per-run settings, times, scores, and token counts. Use the run ID to find its [scored puzzle submission](answers/study1/puzzles.json) or [proof audit entry](results/proof-audit-study1.md). The audit links to the actual files and includes seven passing submissions from two superseded runs, excluded from scoring. Logs contain turn summaries. Full private boards, CLI sessions, and tracing credentials are unnecessary for the offline checks.

## Design a study

Copy [example.json](studies/example.json), choose a fresh tag, and edit it. Each job combines a problem, a setup, and a repeat. The runner passes `common` flags followed by the setup flags to [run.ts](../harness/swarm/run.ts). Set `parallel` to control how many jobs run together. Each team can start several agents at once. Repeats label separate attempts and do not make model output deterministic.

- For a puzzle, use `sb-<folder>` where the [folder](../problems/) contains `task.json` and `check.py`. For a proof, use a question ID such as `erdos-966`.
- Change `--solo-engine` and its matching `--codex-model`, `--claude-model`, or `--gemini-model` flag. For example, use `["--arm", "solo", "--solo-engine", "claude"]` for a Claude setup. Change the [role briefs](../harness/swarm/roles.ts) to test different instructions.
- Keep `--blind` for comparisons. It hides solution references and disables web tools. Use `--no-report` to skip the extra Claude report, and `--no-trace` to disable external tracing. Set `--max-wait-hours` to 0 to stop on a plan limit.
- After [starting the server](../harness/README.md), run the study. The example below overrides the file's tag.

```sh
node bench/run-study.ts bench/studies/example.json --tag trial --dry-run
node bench/run-study.ts bench/studies/example.json --tag trial
node bench/table.ts trial
node bench/answers.ts trial
```

New logs, answers, and results go under ignored `bench/local/`. The runner skips completed jobs with the same tag. If a job failed after creating a database row, inspect its log and choose a new tag to avoid counting two attempts. Run `node bench/analysis/proof-audit.ts trial` for studies with Lean problems.

## Run all seven setups

The main comparison was collected in four batches. Run these in order with the same fresh tag, all three CLIs, and both checkers. A full pass can take days, including waits for plan limits. Check model availability first.

```sh
node bench/run-study.ts bench/studies/study1.json --tag replication
node bench/run-study.ts bench/studies/study1-gemini.json --tag replication
node bench/run-study.ts bench/studies/study1-teams2.json --tag replication
node bench/run-study.ts bench/studies/study1-bestof.json --tag replication
node bench/table.ts replication
```

| File | Setup names in the data |
|---|---|
| [First batch](studies/study1.json) | `solo-codex`, `solo-claude`, `swarm` (protocol team), and `independent` (best of 5 specialists) |
| [Gemini](studies/study1-gemini.json) | `solo-gemini` |
| [Self-organized team](studies/study1-teams2.json) | `leaderless-mixed` |
| [Best of 5 independents](studies/study1-bestof.json) | `best-of-mixed` |
| [Separate exploratory run](studies/codex63.json) | `solo-codex-6.3`, excluded from the main comparison |

## Scoring notes

The [preregistration](../PREREG.md) was written after the first batch and amended before the later runs. Its earlier names “SwarmBench” and “xref” refer to the benchmark and the harness.

- Puzzles use `(score − baseline) / (record − baseline)`. One means the reference was matched. Zero means baseline performance or no valid answer. Negative scores are possible. The last round within the cap counts. The historical fallback to the first round if none fits was never needed in the 128 reported runs.
- Proofs count if the first passing proof's round ended within the cap. If both setups passed, fewer tokens to that round wins. The [comparison script](analysis/comparisons.py) counts wins, losses, and ties and computes the two-sided sign test without ties.
- The table reports elapsed minutes. The [speed analysis](analysis/speed.py) estimates working minutes to the answer, removing plan waits. The [figure data](results/site-data.js) uses working time for the whole run. The [figure exporter](export-site.ts) is specific to the original study and needs the original database for board quotes.
- The early runner estimated usage for timed-out Codex turns in 27 main runs. The archive preserves those values. New runs read local Codex usage logs when available. The original protocol team's puzzle curves were captured before the coordinator's turn, with its tokens included in the next round's cumulative total. New runs include coordinator tokens at the end of that round. Including them retrospectively leaves all eight protocol-team puzzle scores unchanged.
- A December 13 scoring correction includes Gemini tokens spent before plan-limit retries on Erdős #966 and #639. The two proof costs are 155,188 and 811,938 tokens. Both still count. The self-organized team now wins #639 against Gemini, taking that comparison to 4 wins, 9 losses, and 3 ties (p = 0.267). No other reported head-to-head result changed.
