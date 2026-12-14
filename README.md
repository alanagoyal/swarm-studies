# swarm studies

does a team of ai agents beat a single agent on the same budget? i ran seven setups on the same 16 math problems, with up to 1M tokens and 4 hours per problem.

solo codex beat both teams. the protocol team went 0–12–4 against it (wins–losses–ties), and the self-organized team 0–14–2. neither team clearly beat five agents working alone. these are single runs on a small problem set.

[read the post](https://basecase.vc/notes/studying-swarms/) · [compare setups](bench/results/comparisons.md) · [all 112 runs](bench/results/study1.md) · [prompts](harness/swarm/roles.ts)

## results

eight problems are puzzles: build an example, like a big set of points with no three in a line, and a python checker scores it. gap closed is the average share of the distance from a simple baseline to the record. the other eight are erdős problems that need a proof in lean, a language where a computer checks every step.

| setup | how it works | puzzle gap closed | proofs within budget |
|---|---|---:|---:|
| solo codex | gpt-6.2-astra | 98% | 8/8 |
| solo claude | claude opus 5.5 | 92% | 7/8 |
| solo gemini | gemini 4 neon | 92% | 8/8 |
| protocol team | five specialists share a board after round one, and a coordinator assigns work | 95% | 5/8 |
| self-organized team | five peers share a board from the start | 94% | 7/8 |
| best of 5 specialists | the same specialists working apart, with no coordinator | 96% | 6/8 |
| best of 5 independents | five solo agents working apart | 95% | 6/8 |

each five-agent setup has three claude and two codex agents sharing one budget, and the protocol team adds a claude coordinator. tie breakers, token estimates, and limitations are in the [dated rules](PREREG.md) and [scoring notes](bench/README.md).

in a [follow-up run](bench/results/codex63.md), gpt-6.3-astra split 1 through 545 into six sum-free groups on schur 6, beating the reference record of 537.

## check the results

checking that answer needs only python 3:

```sh
git clone https://github.com/alanagoyal/swarm-studies.git
cd swarm-studies
python3 problems/schur-6/check.py problems/schur-6/found/codex63-545.json
```

it should print `"valid": true` and `"score": 545`. with node 24+ and python 3.11+, you can rerun everything from the repo root:

```sh
node bench/verify.ts
node bench/table.ts study1 --archive
python3 bench/analysis/comparisons.py
```

this reruns the checkers on all 64 scored puzzle answers, checks the saved proofs against their audit hashes, and rebuilds both results tables. to check a proof's math yourself, [replay it in lean](harness/README.md#replay-a-proof).

## run a study

a dry run prints the jobs without starting any agents:

```sh
node bench/run-study.ts bench/studies/example.json --dry-run
```

to run it for real, [set up the harness](harness/README.md) (one signed-in agent, docker, and a five-minute limit), then [edit the study](bench/README.md#design-a-study) to change the models, prompts, budgets, or problems. the original 112 runs used about 88M tokens.

## layout

- [bench](bench/): study definitions, scoring, [logs](bench/logs/), [answers](bench/answers/), [audits](bench/results/proof-audit-study1.md), and [analysis](bench/analysis/)
- [harness](harness/): agent runner, local board, model adapters, and lean checker
- [problems](problems/): puzzle statements, python checkers, baselines, and reference constructions
- [screen](screen/LEAN-SHORTLIST.md): how the erdős problems were picked

## license

[mit](LICENSE) for original code and docs. bundled material is listed in [sources and licenses](NOTICE.md).
