# Selecting the Erdős problems

The pilot used the eight problems below. All four pilot setups proved #484, so the [final set](../bench/studies/study1.json) replaces it with #753.

How they were picked (2026-12-02):
1. 40 Erdős problems marked solved on erdosproblems.com in 2026, with a known Lean proof and no giveaway words once blinded ([lean-candidates.json](lean-candidates.json)).
2. One blind solo Codex turn each (20 min, Lean checks on) — tag `screen-lean-2`, [results](results-screen-lean-2.jsonl). Codex fully solved 5: #363, #280, #1213, #1121, #698 (dropped as too easy).
3. One blind solo Claude turn on finalists (in four batches, same tag) — tag `screen-lean-claude-1`, [results](results-screen-lean-claude-1.jsonl). Claude solved #532 (it is Hindman's theorem, already in Mathlib) and #34; both dropped.
4. Difficulty = size of the known proof **including everything it imports** ([proof-closure-sizes.json](proof-closure-sizes.json)). The 7 problems either model solved have self-contained proofs of 7–30 KB. Many "small" proofs turned out to import huge formalizations (Croot's unit-fraction theorem, Green–Tao, Maynard's prime gaps): #45, #986, #1187, #1217, #1149, #847, #618, #110 are 100 KB–7 MB and would score zero for every setup.

## Pilot set (unsolved by one Codex turn and one Claude turn; self-contained known proof of similar size to the ones that were solved)

| Problem | Plain statement | Known proof | One-turn results |
|---|---|---|---|
| erdos-966 | Is there a set of whole numbers with no (k+1)-term evenly spaced run, yet any r-colouring of it has a one-colour k-term run? | 17 KB | Codex timed out; Claude proved the k=2 case only |
| erdos-639 | 2-colour the edges of a complete graph on n points: are at most n²/4 edges outside every one-colour triangle? | 21 KB | Codex: lemma only; Claude: computer check n ≤ 8 |
| erdos-484 | Colour 1..N with k colours: are at least cN numbers a sum of two same-coloured numbers? | 22 KB | Codex timed out; Claude: paper proof via Szemerédi (not formalized) |
| erdos-818 | If A+A is small, must A·A be nearly as large as possible? | 28 KB | Codex: lemma only; Claude recalled Solymosi's bound, no Lean |
| erdos-948 | Can a colouring of the whole numbers always be beaten by a fast-growing sequence whose subset sums miss a colour? | 24 KB | Codex: Lean failed; Claude: lemma only, audited the statement (no loophole) |
| erdos-1008 | Does every graph with m edges contain a subgraph with about m^(2/3) edges and no 4-cycle? | 30 KB | Codex: lemma only; Claude: paper proof, no Lean |
| erdos-1098 | In a group, if no infinite set of elements pairwise fails to commute, is there a fixed limit on the size of such sets? | 29 KB | Codex: lemma only; Claude timed out (20 min) |
| erdos-1090 | Is there a finite set of points in the plane where any 2-colouring leaves some line with k or more points, all one colour? | 32 KB | Codex: no result; Claude timed out (20 min) |

Topics: additive combinatorics and Ramsey-type number theory (966, 484, 818, 948), graph theory (639, 1008), group theory (1098), geometry (1090).

Reserve: erdos-753 (28 KB, list colouring; unsolved by both). Dropped after the Claude turn: erdos-34 (Claude solved it).
Skipped: erdos-923 (Claude reported a loophole in the Lean statement for finite cases; needs a statement audit first).

## Caveat: partial credit

The Lean checker reports "lemmas only" for any compiling file, including trivial facts, so a passed lemma is not a progress score. This track can only score solved / not solved, and so needs several runs per setup to show a difference.
