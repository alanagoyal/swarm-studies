# Working on swarm-studies

Read [PLAN.md](PLAN.md) for scope and [bench/README.md](bench/README.md) for scoring before changing the benchmark.

- Preserve the dated preregistration, run logs, and raw answers. Explain any scoring corrections, verify them against the logs, and regenerate all affected tables.
- Use a fresh experiment tag. Local output belongs in `bench/local/`. Keep credentials, databases, and provider sessions out of Git.
- Run `node bench/verify.ts` from the root. For harness changes, also run `npm test`, `npm run typecheck`, and `npm run build` from `harness/`. See the [harness guide](harness/README.md) for smoke tests.
- Live model runs use subscription quota. Run them only when requested.
- Use plain language and the Oxford comma. Write commit messages, PR titles, and PR descriptions in lowercase. Keep PRs concise. Commit or push only when asked.
