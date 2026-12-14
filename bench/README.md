# bench

study definitions, scoring, logs, answers, and analysis. run everything from the repo root with node 24+ and python 3.11+. the archive checks below use only their standard libraries.

## read the archive

```sh
node bench/verify.ts
node bench/table.ts study1 --archive
node bench/table.ts codex63 --archive
python3 bench/analysis/comparisons.py
python3 bench/analysis/sameness.py
python3 bench/analysis/speed.py
```

the last three print [head-to-head results](results/comparisons.md), [answer overlap](results/sameness-study1.md), and [time to the scored answer](results/speed-study1.md), each with a saved table to compare against. the separate [memory study](results/memory-check.md) covers some early runs and needs numpy and networkx.

the [main snapshot](results/study1.json) has each run's settings, times, scores, and token counts. use a run id to find its [scored puzzle answer](answers/study1/puzzles.json) or [proof audit entry](results/proof-audit-study1.md). the audit links to the proof files and includes seven passing proofs from two superseded runs that aren't scored. logs hold turn summaries. the offline checks don't need the private boards, cli sessions, or tracing keys.

## design a study

copy [example.json](studies/example.json), pick a fresh tag, and edit it. each job is a problem, a setup, and a repeat. the runner passes the `common` flags, then the setup's flags, to [run.ts](../harness/swarm/run.ts). `parallel` sets how many jobs run at once, and each team job can start several agents. repeats label separate attempts and don't make model output deterministic.

- **problems:** use `sb-<folder>` for a puzzle whose [folder](../problems/) has `task.json` and `check.py`, or a question id like `erdos-966` for a proof.
- **models:** change `--solo-engine` and the matching `--codex-model`, `--claude-model`, or `--gemini-model`. for example, `["--arm", "solo", "--solo-engine", "claude"]` is a claude setup.
- **prompts:** edit the [role briefs](../harness/swarm/roles.ts).
- **flags:** keep `--blind` for comparisons (it hides solution references and turns off web tools). `--no-report` skips the extra claude report, `--no-trace` turns off external tracing, and `--max-wait-hours 0` stops on a plan limit instead of waiting.

after [starting the server](../harness/README.md), run it. this example overrides the file's tag:

```sh
node bench/run-study.ts bench/studies/example.json --tag trial --dry-run
node bench/run-study.ts bench/studies/example.json --tag trial
node bench/table.ts trial
node bench/answers.ts trial
```

new logs, answers, and results go in the ignored `bench/local/`. the runner skips finished jobs with the same tag. if a job failed after creating a database row, read its log and use a new tag so two attempts aren't counted. for lean problems, also run `node bench/analysis/proof-audit.ts trial`.

## run all seven setups

the main comparison ran in four batches. run them in order with the same fresh tag, all three clis, and both checkers. a full pass can take days with plan-limit waits, so check model availability first.

```sh
node bench/run-study.ts bench/studies/study1.json --tag replication
node bench/run-study.ts bench/studies/study1-gemini.json --tag replication
node bench/run-study.ts bench/studies/study1-teams2.json --tag replication
node bench/run-study.ts bench/studies/study1-bestof.json --tag replication
node bench/table.ts replication
```

| file | setup names in the data |
|---|---|
| [first batch](studies/study1.json) | `solo-codex`, `solo-claude`, `swarm` (protocol team), and `independent` (best of 5 specialists) |
| [gemini](studies/study1-gemini.json) | `solo-gemini` |
| [self-organized team](studies/study1-teams2.json) | `leaderless-mixed` |
| [best of 5 independents](studies/study1-bestof.json) | `best-of-mixed` |
| [follow-up run](studies/codex63.json) | `solo-codex-6.3`, not part of the main comparison |

## scoring notes

the [preregistration](../PREREG.md) was written after the first batch and amended before the later runs. its older names, swarmbench and xref, mean the benchmark and the harness.

- **puzzles** score `(score − baseline) / (record − baseline)`: 1 matches the record, 0 is the baseline or no valid answer, and below 0 is possible. the last round within the cap counts. the fallback to round 1 when no round fits was never needed in the 128 reported runs.
- **proofs** count if the round with the first passing proof ended within the cap. if both setups passed, fewer tokens to that round wins. the [comparison script](analysis/comparisons.py) counts wins, losses, and ties and runs a two-sided sign test without ties.
- **time:** the table shows elapsed minutes. the [speed analysis](analysis/speed.py) estimates working minutes to the answer with plan waits removed, and the [figure data](results/site-data.js) uses working time for the whole run. the [figure exporter](export-site.ts) is specific to the original study and needs the original database for board quotes.
- **codex estimates:** the early runner estimated usage for timed-out codex turns in 27 main runs, and the archive keeps those values. new runs read codex's local usage logs when they can.
- **coordinator tokens:** the original protocol team's puzzle curves were recorded before the coordinator's turn, so its tokens landed in the next round's total. new runs count them at the end of their round. counting them that way after the fact leaves all eight protocol-team puzzle scores unchanged.
- **december 13 correction:** gemini tokens spent before plan-limit retries on erdős #966 and #639 are now counted, making those proofs cost 155,188 and 811,938 tokens. both still count. the self-organized team now wins #639 against gemini, so that comparison is 4–9–3 (p = 0.267). no other head-to-head result changed.
