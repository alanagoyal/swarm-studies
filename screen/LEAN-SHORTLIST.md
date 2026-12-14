# selecting the erdős problems

the pilot used the eight problems below. all four pilot setups proved #484, so the [final set](../bench/studies/study1.json) replaces it with #753.

how they were picked (2026-12-02):
1. 40 erdős problems marked solved on erdosproblems.com in 2026, with a known lean proof and no giveaway words once blinded ([lean-candidates.json](lean-candidates.json)).
2. one blind solo codex turn each (20 min, lean checks on) — tag `screen-lean-2`, [results](results-screen-lean-2.jsonl). codex fully solved 5: #363, #280, #1213, #1121, #698 (dropped as too easy).
3. one blind solo claude turn on finalists (in four batches, same tag) — tag `screen-lean-claude-1`, [results](results-screen-lean-claude-1.jsonl). claude solved #532 (it is hindman's theorem, already in mathlib) and #34; both dropped.
4. difficulty = size of the known proof **including everything it imports** ([proof-closure-sizes.json](proof-closure-sizes.json)). the 7 problems either model solved have self-contained proofs of 7–30 KB. many "small" proofs turned out to import huge formalizations (croot's unit-fraction theorem, green–tao, maynard's prime gaps): #45, #986, #1187, #1217, #1149, #847, #618, #110 are 100 KB–7 MB and would score zero for every setup.

## pilot set (unsolved by one codex turn and one claude turn; self-contained known proof of similar size to the ones that were solved)

| problem | plain statement | known proof | one-turn results |
|---|---|---|---|
| erdos-966 | is there a set of whole numbers with no (k+1)-term evenly spaced run, yet any r-coloring of it has a one-color k-term run? | 17 KB | codex timed out; claude proved the k=2 case only |
| erdos-639 | 2-color the edges of a complete graph on n points: are at most n²/4 edges outside every one-color triangle? | 21 KB | codex: lemma only; claude: computer check n ≤ 8 |
| erdos-484 | color 1..N with k colors: are at least cn numbers a sum of two same-colored numbers? | 22 KB | codex timed out; claude: paper proof via szemerédi (not formalized) |
| erdos-818 | if A+A is small, must A·A be nearly as large as possible? | 28 KB | codex: lemma only; claude recalled solymosi's bound, no lean |
| erdos-948 | can a coloring of the whole numbers always be beaten by a fast-growing sequence whose subset sums miss a color? | 24 KB | codex: lean failed; claude: lemma only, audited the statement (no loophole) |
| erdos-1008 | does every graph with m edges contain a subgraph with about m^(2/3) edges and no 4-cycle? | 30 KB | codex: lemma only; claude: paper proof, no lean |
| erdos-1098 | in a group, if no infinite set of elements pairwise fails to commute, is there a fixed limit on the size of such sets? | 29 KB | codex: lemma only; claude timed out (20 min) |
| erdos-1090 | is there a finite set of points in the plane where any 2-coloring leaves some line with k or more points, all one color? | 32 KB | codex: no result; claude timed out (20 min) |

topics: additive combinatorics and ramsey-type number theory (966, 484, 818, 948), graph theory (639, 1008), group theory (1098), geometry (1090).

reserve: erdos-753 (28 KB, list coloring; unsolved by both). dropped after the claude turn: erdos-34 (claude solved it).
skipped: erdos-923 (claude reported a loophole in the lean statement for finite cases; needs a statement audit first).

## caveat: partial credit

the lean checker reports "lemmas only" for any compiling file, including trivial facts, so a passed lemma is not a progress score. this track can only score solved / not solved, and so needs several runs per setup to show a difference.
