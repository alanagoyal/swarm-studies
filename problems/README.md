# problems

one folder per improve-the-number problem. agents never see or write the checker's code beyond its input format; the checker is ours.

## add a puzzle

copy a small example such as [schur 6](schur-6/). use a lowercase folder name with letters, digits, and hyphens. the server loads folders containing both `task.json` and `check.py` at startup. some historical screening folders contain only reference material and a checker.

1. put the public instructions in [task.json](schur-6/task.json). keep the record holder, source url, and construction out of the prompt. set `goal` to `max` or `min`.
2. write a checker that treats the candidate as data. test a valid baseline, a record construction when available, and invalid examples. checkers run on the host.
3. save the baseline score in `baseline/score.json` and the dated record in `record.json`. the record must match `task.json` and differ from the baseline.
4. restart the harness server, add `sb-<folder>` to a [study file](../bench/studies/example.json), and use a new tag.

## folder layout

```
problems/<slug>/
  task.json        title, statement, goal, record, format, score, and tags for agents
  README.md        goal, plain-English statement, record + source, candidate format, baseline
  check.py         the checker
  record.json      metadata: {"goal": "max"|"min", "record": <number>, "holder": "...", "year": ..., "source_url": "...", "confirmed_on": "YYYY-MM-DD", "quote": "<exact text from the source stating the record>"}
  record/          the record construction itself, when the source publishes it (e.g. record/candidate.json)
  baseline/        a quick naive attempt (greedy/random, under a minute) and its score
```

## checker contract

- `python3 check.py <candidate.json>` prints one json line `{"valid": true|false, "score": <number|null>, "reason": "..."}` and exits 0 if valid, 1 if invalid.
- python 3 standard library only (no numpy). runs in under ~30 seconds on a laptop for a record-sized candidate.
- exact arithmetic wherever possible (integers, `fractions.Fraction`). real numbers arrive as decimal strings or integers and are converted exactly; no tolerances. if a constraint is not met exactly, the candidate is invalid (the agent can shrink by 1e-12 to be safe).
- adversarial inputs: wrong sizes, duplicates, nan/inf, huge inputs, wrong types must all be rejected cleanly, never crash or hang.
- the record construction from the source must pass and reproduce the record value. that is the test that the checker and the record agree.
