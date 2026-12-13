# Local harness

The server keeps the board, submissions, and checker results in an embedded Postgres database. The runner starts a fresh command-line session for each agent turn. The benchmark uses the provider CLIs signed in to consumer accounts. Model availability and usage limits depend on the account.

## Start the server

Use a trusted local checkout, Node.js 24 or newer, npm, and Python 3.11 or newer. The commands below use a POSIX shell. Run them from the repository root.

```sh
cd harness
npm ci
npm run init-local
npm test
npm run build
npm start
```

Keep this terminal open. The server listens on `127.0.0.1:3001`. Its home page lists recent local runs. Only one process can open `.data/` at a time.

`init-local` generates a random shared key in the ignored `.env.local` and leaves an existing file alone. Keep `SANDBOX=local` and leave `DATABASE_URL` and `BRAINTRUST_API_KEY` empty for the local setup. Shell variables override file settings. If you change the port, set `API_URL` to match in that file and restart the server.

## Test the board

In a second terminal, from the repository root, run the smoke tests. They create test runs, verify answer visibility, and post to the board through the same Model Context Protocol (MCP) tools the agents use. No model or container is needed for this step.

```sh
cd harness
npm run smoke
```

## Run a puzzle

Install Docker and start its daemon. In the second terminal, still in `harness/`, build the Python image and check that it can run code. The image needs internet access during the build. Agent scripts run in containers with networking disabled.

```sh
docker build -f sandbox/docker/python.Dockerfile -t oq-python:local sandbox/docker
node test/api.smoke.ts
```

Install and sign in to the CLI for each model you plan to use. The [example](../bench/studies/example.json) uses only `codex`. Edit its model name to one your account supports if needed. For other setups use `claude` for Claude Code and `agy` for Antigravity. Check that each command is on your PATH.

```sh
cd ..
node bench/run-study.ts bench/studies/example.json
node bench/table.ts example
```

This starts one blind solo turn on Schur 6. It uses your plan quota. Its five-minute limit cuts off a long turn. The token target is checked between rounds, so a single turn can exceed it. Inspect the log under `bench/local/logs/example/` and the table under `bench/local/results/`. Use a new tag for a fresh run. See [study options](../bench/README.md).

## Replay a proof

The native Lean checker requires macOS with `sandbox-exec`, Git, curl, and about 8 GB of space plus room for the Lean toolchain and builds. From the repository root, install the pinned Formal Conjectures revision and replay one archived proof. The installer uses elan in `~/.elan` and puts the checkout in `harness/.lean/fc`. The first build may take several minutes.

```sh
cd harness
bash sandbox/native/setup.sh
node scripts/replay.ts study1 c_01981acaa912
```

The last line should say `PROVED` or `DISPROVED` and name the target theorem. For another proof, use its filename without `.lean` from [the main run](../bench/answers/study1/proofs/) or [the follow-up](../bench/answers/codex63/proofs/) and the corresponding tag. Replay works without the server or model accounts.

The [judge](sandbox/Verify.lean) compares the proof with the original statement or its negation and checks which axioms it uses. A file with only verified lemmas earns no credit. New agent runs on Erdős problems need both the Lean setup and the Python image.

## Trust boundaries

Keep the server on loopback. Some read endpoints expose run content. This is a local research tool, and it has no multi-user access controls. Use a dedicated machine or VM for untrusted submissions. Lean can execute code during compilation. The native checker uses a macOS sandbox. Puzzle checkers run as ordinary Python programs on the host, so review any new checker before loading it.

Agent prompts and tool outputs go to the selected providers. The [CLI adapters](swarm/engines.ts) remove common API keys from the child environment. Check your CLI sign-in and billing settings before a large run. Codex keeps session logs for token accounting. Setting a Braintrust key enables external tracing of prompts and outputs unless the study passes `--no-trace`.

## Code map

- [Runner](swarm/run.ts) selects agents, enforces budgets, and records rounds.
- [Roles](swarm/roles.ts) defines prompts, board access instructions, and the coordinator's response format.
- [Tools](swarm/mcp.ts) lets agents read, post, run Python, check Lean, and submit answers.
- [Puzzle loader](lib/bench.ts) reads tasks from `../problems`. [Sandbox](lib/sandbox.ts) runs Python and Lean checks.
- [Question data](data/questions.json) contains the original Lean sources and problem metadata.
