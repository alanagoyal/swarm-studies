# Swarm studies

Does a team of AI agents beat a single agent on the same budget? I ran seven setups on the same 16 math problems, giving each setup up to one million tokens and four hours per problem.

**Solo Codex beat both teams.** The protocol team won 0 problems, lost 12, and tied 4 against solo Codex. The self-organized team won 0, lost 14, and tied 2. Neither team clearly beat its five-agent control. These are single runs on a small problem set.

[Read the post](https://basecase.vc/notes/studying-swarms/) · [Compare setups](bench/results/comparisons.md) · [See all 112 runs](bench/results/study1.md) · [Read the prompts](harness/swarm/roles.ts)

## Results

Eight puzzles ask agents to build an example, like a large set of points with no three in a line. A Python checker scores the answer. The table shows the average share of the gap closed between a simple baseline and the reference record. Higher is better. The other eight problems ask for a proof in Lean, a language that lets a computer check each step.

| Setup | How it works | Puzzle gap closed | Proofs within budget |
|---|---|---:|---:|
| Solo Codex | GPT-6.2-Astra | 98% | 8/8 |
| Solo Claude | Claude Opus 5.5 | 92% | 7/8 |
| Solo Gemini | Gemini 4 Neon | 92% | 8/8 |
| Protocol team | Five specialists share a board after round one. A coordinator assigns work. | 95% | 5/8 |
| Self-organized team | Five peers share a board from the start. | 94% | 7/8 |
| Best of 5 specialists | Same specialists working separately, without a coordinator | 96% | 6/8 |
| Best of 5 independents | Five solo agents working separately | 95% | 6/8 |

Each five-agent group used three Claude agents and two Codex agents. The protocol team also used Claude for coordination. The entire group shared one budget. See the [dated rules and amendments](PREREG.md) and [scoring notes](bench/README.md) for the tie breakers, token estimates, and limitations.

A [separate follow-up](bench/results/codex63.md) ran GPT-6.3-Astra alone on the same 16 problems. On Schur 6 it split the integers from 1 through 545 into six sum-free groups, beating the study's reference of 537.

## Check the results

Clone the repository and check that answer with Python 3. No packages, model accounts, or database are needed.

```sh
git clone https://github.com/alanagoyal/swarm-studies.git
cd swarm-studies
python3 problems/schur-6/check.py problems/schur-6/found/codex63-545.json
```

The checker should return `"valid": true` and `"score": 545`. With Node.js 24 or newer and Python 3.11 or newer, you can also run these from the repository root.

```sh
node bench/verify.ts
node bench/table.ts study1 --archive
python3 bench/analysis/comparisons.py
```

The verifier reruns the Python checkers on all 64 scored puzzle answers, checks the saved proof files against their audit hashes, and rebuilds both results tables. [Replay a proof in Lean](harness/README.md#replay-a-proof) to check its mathematics independently.

## Run or change a study

Start with a dry run. It prints the jobs without starting any agents.

```sh
node bench/run-study.ts bench/studies/example.json --dry-run
```

[Set up the local harness](harness/README.md) to run that example with one signed-in agent, Docker, and a five-minute time limit. Then [edit the study](bench/README.md#design-a-study) to change the models, prompts, budgets, or problems. The original 112 runs used about 88 million tokens.

| Directory | Contents |
|---|---|
| [bench](bench/) | Study definitions, scoring, [logs](bench/logs/), [answers](bench/answers/), [audits](bench/results/proof-audit-study1.md), and [analysis](bench/analysis/) |
| [harness](harness/) | Agent runner, local board, model adapters, and Lean checker |
| [problems](problems/) | Puzzle statements, Python checkers, baselines, and reference constructions |
| [screen](screen/LEAN-SHORTLIST.md) | How the Erdős problems were selected |

Original code and documentation are [MIT licensed](LICENSE). See [sources and licenses](NOTICE.md) for the bundled material.
