# Study design

The question is whether sharing work helps AI agents solve math problems under one fixed budget. A larger team divides that budget among more agents, including any coordinator. The [preregistration](PREREG.md) records the original predictions and amendments. The [study guide](bench/README.md) maps each setup to its configuration.

## What stays fixed

- Every setup gets the same eight [construction puzzles](problems/SHORTLIST.md) and eight [Erdős problems](screen/LEAN-SHORTLIST.md), with one run per problem.
- A run has a target of one million tokens, four hours of working time, and 30 minutes per turn. Agents work without web access.
- Each puzzle has a trusted checker, a baseline, and a dated reference score. A proof must pass the [Lean judge](harness/sandbox/Verify.lean).
- The protocol team and the self-organized team each have a control with five agents working separately. Compare each team with its control, each solo agent, and the other team.

## How to extend it

For a new comparison, record the hypothesis and scoring rule before starting. Give each condition a distinct setup name. Save the configuration, model versions, run logs, and scored answers together. A new model run belongs in a separate experiment, as in the [GPT-6.3-Astra follow-up](bench/studies/codex63.json).

The article is maintained separately on [Basecase](https://basecase.vc/notes/studying-swarms/). The code, inputs, and evidence for the comparison live here.
