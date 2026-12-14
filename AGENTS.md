# working on swarm-studies

read [PLAN.md](PLAN.md) for scope and [bench/README.md](bench/README.md) for scoring before changing the benchmark.

- preserve the dated preregistration, run logs, and raw answers. explain any scoring corrections, verify them against the logs, and regenerate all affected tables.
- use a fresh experiment tag. local output belongs in `bench/local/`. keep credentials, databases, and provider sessions out of git.
- run `node bench/verify.ts` from the root. for harness changes, also run `npm test`, `npm run typecheck`, and `npm run build` from `harness/`. see the [harness guide](harness/README.md) for smoke tests.
- live model runs use subscription quota. run them only when requested.
- use plain language and the oxford comma. write commit messages, pr titles, and pr descriptions in lowercase. keep prs concise. commit or push only when asked.
