# harness

the local server and runner behind the study. the server keeps the board, submissions, and checker results in an embedded postgres database, and the runner starts a fresh cli session for each agent turn. agents run through the provider clis signed in to consumer plans, so model access and limits depend on your account.

## start the server

you need a trusted local checkout, node 24+, npm, python 3.11+, and a posix shell. from the repo root:

```sh
cd harness
npm ci
npm run init-local
npm test
npm run build
npm start
```

keep this terminal open. the server listens on `127.0.0.1:3001` and its home page lists recent local runs. only one process can open `.data/` at a time.

`init-local` writes a random shared key to the ignored `.env.local` and leaves an existing file alone. for local use, keep `SANDBOX=local` and leave `DATABASE_URL` and `BRAINTRUST_API_KEY` empty. shell variables override the file. if you change the port, set `API_URL` to match and restart the server.

## test the board

in a second terminal, run the smoke tests. they create test runs, check answer visibility, and post to the board through the same mcp tools the agents use. no model or container is needed.

```sh
cd harness
npm run smoke
```

## run a puzzle

install docker and start it. still in `harness/`, build the python image and check that it runs code. the build needs internet, but agent scripts run with networking off.

```sh
docker build -f sandbox/docker/python.Dockerfile -t oq-python:local sandbox/docker
node test/api.smoke.ts
```

install and sign in to the cli for each model you plan to use: `codex`, `claude` for claude code, or `agy` for antigravity, each on your `PATH`. the [example](../bench/studies/example.json) only uses `codex`. change its model name if your account doesn't have it.

```sh
cd ..
node bench/run-study.ts bench/studies/example.json
node bench/table.ts example
```

this starts one blind solo turn on schur 6 and uses your plan quota. a five-minute limit cuts off a long turn. the token target is checked between rounds, so a single turn can go over it. the log goes to `bench/local/logs/example/` and the table to `bench/local/results/`. use a new tag for a fresh run, and see [study options](../bench/README.md).

## replay a proof

the lean checker needs macos with `sandbox-exec`, git, curl, and about 8 GB plus room for the lean toolchain and builds. this installs the pinned formal conjectures revision (elan in `~/.elan`, the checkout in `harness/.lean/fc`) and replays one archived proof. the first build can take several minutes.

```sh
cd harness
bash sandbox/native/setup.sh
node scripts/replay.ts study1 c_01981acaa912
```

the last line should say `PROVED` or `DISPROVED` and name the target theorem. for another proof, use its filename without `.lean` from [the main run](../bench/answers/study1/proofs/) or [the follow-up](../bench/answers/codex63/proofs/), with the matching tag. replay doesn't need the server or model accounts.

the [judge](sandbox/Verify.lean) checks that the proof matches the original statement or its negation, and which axioms it uses. a file of verified lemmas alone earns no credit. new agent runs on erdős problems need both the lean setup and the python image.

## trust boundaries

- keep the server on loopback. some read endpoints expose run content, and there are no multi-user access controls.
- use a dedicated machine or vm for untrusted submissions. lean can run code while compiling, so the native checker uses a macos sandbox.
- puzzle checkers run as plain python on the host, so review any new checker before loading it.
- agent prompts and tool outputs go to the selected providers. the [cli adapters](swarm/engines.ts) strip common api keys from the child environment. check your cli sign-in and billing before a big run.
- codex keeps session logs for token counting. a braintrust key turns on external tracing of prompts and outputs unless the study passes `--no-trace`.

## code map

- [runner](swarm/run.ts): picks agents, enforces budgets, and records rounds
- [roles](swarm/roles.ts): prompts, board instructions, and the coordinator's response format
- [tools](swarm/mcp.ts): read, post, run python, check lean, and submit answers
- [puzzle loader](lib/bench.ts): reads tasks from `../problems`
- [sandbox](lib/sandbox.ts): runs python and lean checks
- [question data](data/questions.json): the original lean sources and problem metadata
