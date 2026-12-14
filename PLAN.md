# study design

the question is whether sharing work helps ai agents solve math problems under one fixed budget. a larger team divides that budget among more agents, including any coordinator. the [preregistration](PREREG.md) records the original predictions and amendments. the [study guide](bench/README.md) maps each setup to its configuration.

## what stays fixed

- every setup gets the same eight [construction puzzles](problems/SHORTLIST.md) and eight [erdős problems](screen/LEAN-SHORTLIST.md), with one run per problem.
- a run has a target of one million tokens, four hours of working time, and 30 minutes per turn. agents work without web access.
- each puzzle has a trusted checker, a baseline, and a dated reference score. a proof must pass the [lean judge](harness/sandbox/Verify.lean).
- the protocol team and the self-organized team each have a control with five agents working separately. compare each team with its control, each solo agent, and the other team.

## how to extend it

for a new comparison, record the hypothesis and scoring rule before starting. give each condition a distinct setup name. save the configuration, model versions, run logs, and scored answers together. a new model run belongs in a separate experiment, as in the [gpt-6.3-astra follow-up](bench/studies/codex63.json).

the article is maintained separately on [basecase](https://basecase.vc/notes/studying-swarms/). the code, inputs, and evidence for the comparison live here.
