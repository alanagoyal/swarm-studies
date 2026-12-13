# Problems

One folder per improve-the-number problem. Agents never see or write the checker's code beyond its input format; the checker is ours.

## Add a puzzle

Copy a small example such as [Schur 6](schur-6/). Use a lowercase folder name with letters, digits, and hyphens. The server loads folders containing both `task.json` and `check.py` at startup. Some historical screening folders contain only reference material and a checker.

1. Put the public instructions in [task.json](schur-6/task.json). Keep the record holder, source URL, and construction out of the prompt. Set `goal` to `max` or `min`.
2. Write a checker that treats the candidate as data. Test a valid baseline, a record construction when available, and invalid examples. Checkers run on the host.
3. Save the baseline score in `baseline/score.json` and the dated record in `record.json`. The record must match `task.json` and differ from the baseline.
4. Restart the harness server, add `sb-<folder>` to a [study file](../bench/studies/example.json), and use a new tag.

## Folder layout

```
problems/<slug>/
  task.json        title, statement, goal, record, format, score, and tags for agents
  README.md        goal, plain-English statement, record + source, candidate format, baseline
  check.py         the checker
  record.json      metadata: {"goal": "max"|"min", "record": <number>, "holder": "...", "year": ..., "source_url": "...", "confirmed_on": "YYYY-MM-DD", "quote": "<exact text from the source stating the record>"}
  record/          the record construction itself, when the source publishes it (e.g. record/candidate.json)
  baseline/        a quick naive attempt (greedy/random, under a minute) and its score
```

## Checker contract

- `python3 check.py <candidate.json>` prints one JSON line `{"valid": true|false, "score": <number|null>, "reason": "..."}` and exits 0 if valid, 1 if invalid.
- Python 3 standard library only (no numpy). Runs in under ~30 seconds on a laptop for a record-sized candidate.
- Exact arithmetic wherever possible (integers, `fractions.Fraction`). Real numbers arrive as decimal strings or integers and are converted exactly; no tolerances. If a constraint is not met exactly, the candidate is invalid (the agent can shrink by 1e-12 to be safe).
- Adversarial inputs: wrong sizes, duplicates, NaN/inf, huge inputs, wrong types must all be rejected cleanly, never crash or hang.
- The record construction from the source must pass and reproduce the record value. That is the test that the checker and the record agree.
