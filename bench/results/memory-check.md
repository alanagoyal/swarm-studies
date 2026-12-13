# Memory check: did the agents remember the 2026 records or rebuild them?

Pre-registered in `PREREG.md` ("Memory check"). Done 2026-12-08 on the first-pass (`study1`) runs. This early analysis covers solo Codex, solo Claude, and the two original five-agent groups. It excludes the later setups.

## Short answer

- **Degree–diameter (5, 3), 76 vertices.** Every 76-vertex graph the agents built (3 runs, 8 graphs on the
  boards) is **the same graph as the published record**, vertex for vertex up to relabelling. This can't be memory: the
  record was posted on 27 November 2026, months after both models' training cutoffs, and web access was off. The
  agents rebuilt it on their own by the same route its discoverer used: look only at graphs that the symmetric group
  S5 maps to themselves. The boards show the search step by step.
- **Kissing number in 11 dimensions, 604.** Only solo Codex reached 604. **Its scored answer (round 2) is a different
  configuration from the published one**, but it is built on the same plan: the same 496-vector core (proved
  congruent) plus 108 more vectors placed with the help of a three-dimensional frame, using a different frame. In
  round 6 it posted another 604 that **is the published configuration** up to rotation and reflection. The published
  604 was on GitHub from 12 April 2026, before GPT-6.2-Astra's training cutoff (18 May 2026). So I can't rule out
  that the model half-remembered how it was built. The board reads as a derivation, though, and the agent never
  mentioned the source.

## Method

1. **Agent answers.** Read-only GETs to the local harness server (`/api/runs?experiment=study1`, `/api/runs/<id>`,
   `/api/runs/<id>/submissions`; script `bench/analysis/memory/fetch_runs.py`). The API returns only each run's
   **best** answer (the first one to reach the top score), not every valid submission. The database is embedded
   in the running server, so I didn't open it directly. The other record-level answers the agents posted were
   rebuilt from the construction code on their boards. That code was transcribed by hand into
   `rebuild_agent_graphs.py` and `rebuild_kissing.py` rather than executed from the board. Every agent answer and
   rebuild passes our `check.py` at the stated score.
2. **Published constructions.** Downloaded into `bench/analysis/memory/published/` and parsed by my own code
   (nothing downloaded was executed; Python run with `-I`).
3. **Graphs** (`compare_graphs.py`): degree sequence, diameter, girth, triangles, 4-cycles, distance distribution,
   adjacency spectrum, automorphism group order and vertex orbits. Isomorphism was decided by a complete
   individualisation–refinement search; a mapping it finds is checked edge by edge. (networkx's VF2 was too slow on
   these regular graphs.)
4. **Kissing configurations** (`compare_kissing.py`): exact Gram matrices over Z[√2], with every cosine computed
   exactly. Invariants: the distribution of pairwise cosines, contacts (pairs at exactly 60°) per vector, whether the
   configuration is antipodal, the spectrum of the frame operator, and colour-refinement cell sizes. Then a complete
   search for a bijection that preserves every pairwise cosine. Two spanning configurations whose normalised Gram
   matrices match under a bijection are congruent by an orthogonal map. So a "same" verdict below is **proof** of the
   same configuration up to rotation and reflection, not just matching invariants. A "different" verdict is backed
   by invariants that differ outright (for example the number of contacts).
5. **Controls** (`controls.py`): the published graph against a random relabelling is found isomorphic; against one
   degree-preserving edge swap it is not; the published 604 against a shuffled copy is found congruent.
   `core_check.py` tests the shared 496-vector core.

## Sources

- 76-vertex graph: Comellas degree–diameter table, https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/desc_g3.html
  ("Obtained by Michel de Messieres (…, November 27, 2026). The search programs were written and run by an AI
  assistant (Anthropic's Claude) … built entirely from the symmetric group S5 … automorphism group is exactly S5,
  with orbits of sizes 1, 5, 5, 5, 20 and 40"). Edge list:
  https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/adjacencies/adjD3/graph_5_3_n76.txt (identical to our
  `problems/degree-diameter-5-3/record/source/`). Zenodo record https://doi.org/10.5281/zenodo.24591010, created
  2026-11-27T14:08 UTC (`zenodo.org/api/records/24591010`).
- Exoo's 72 (1998): https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/adjacencies/adjD3/Exoo_deg5D3_72_.adjlist.txt
- 604 configuration: https://github.com/togethercomputer/EinsteinArena-new-SOTA/tree/main/kissing-number
  (`solutions/solution_n=604_d=11.json`, commit "add n=604" on 2026-04-12; congruent to our
  `problems/kissing-11/record/candidate.json`). Paper: Bianchi, Kwon, Pappu, Zou, arXiv:2606.10402, v1 9 June 2026,
  v2 26 August 2026, https://arxiv.org/abs/2606.10402. Appendix B: a 496-vector backbone plus 96 vectors
  ±e_a ± e_b ± √2·u_j and 12 vectors √2(±u_i ± u_j), with u_1, u_2, u_3 an orthonormal frame in coordinates 8–10.
- Training cutoffs: GPT-6.2-Astra (the Codex model in all runs), "May 18, 2026 knowledge cutoff",
  https://developers.openai.com/api/docs/models/gpt-6.2-astra. Claude Opus 5.5, training data and reliable knowledge
  cutoff June 2026, https://platform.claude.com/docs/en/models/opus-5-5/overview.

| Record | First public | Before Codex cutoff (18 May 2026)? | Before Claude cutoff (June 2026)? |
|---|---|---|---|
| Kissing 604 | GitHub 12 Apr 2026; arXiv 9 Jun 2026 | yes (GitHub only) | yes (GitHub; arXiv borderline) |
| (5,3) = 76 | 27 Nov 2026 | no | no |

A cutoff only says what could be in the training data, not what the model actually learned.

## Degree–diameter (5, 3)

Published 76: 5-regular, girth 4, no triangles, thirty 4-cycles, distances 190 / 715 / 1,945, |Aut| = 120 with vertex
orbits 1, 5, 5, 5, 20, 40 (matching the table's description).

| Run (setup) | Best | Round, tokens when first reached | Verdict |
|---|---|---|---|
| solo Codex `run_ed2c52deb2cb` | 76 | round 4, 395k | **same graph as published** (isomorphic). Its shorter rebuild in round 4 is also isomorphic. |
| independent `run_3f7223b7cfb0` | 76 | round 1 (counterexample agent, Codex) | **same graph.** prover-b (Codex) found it again separately in round 3 using only even permutations (A5); also the same graph. |
| swarm `run_6545e248e9d6` | 76 | round 1 (prover-b, Codex) | **same graph.** counterexample (Codex) found it separately minutes later; also the same graph. |
| solo Claude `run_49cfb4c00c13` | 72 | round 1 | 72 is not the record. Not isomorphic to Exoo's 1998 graph (|Aut| 24 vs 72; different spectrum). Not compared with the fifteen other 72s published in Oct 2026. |

All six independent finds of 76 came from Codex agents. No Claude agent reached 76.

What the agents said about where it came from (all describe a search, none cites a source):
- Swarm counterexample: "The search enumerated invariant edge sets on six vertex orbits of sizes 40, 20, 5, 5, 5,
  and 1 under S5. Including a single fixed vertex allowed the 76-vertex construction to appear 6.62 seconds into the
  S5 search." Just before that it had posted "70 vertices from two permutation actions of S5".
- Independent counterexample: "I enumerated graphs invariant under the symmetric group on five symbols … The
  successful search tested 26,905 graphs in 0.074 seconds."
- Solo Codex: "The construction came from enumerating unions of edge orbits under the symmetric group on five
  labels." This came after two rounds of 76-vertex near misses with 18 and then 6 pairs too far apart.
- Swarm literature agent (Claude), from memory: "I believe it was later raised to 76, but I **cannot recall** who did
  it, which construction … or which group." Independent literature agent: (5,3) "has long been listed as **72**".
- Swarm skeptic (Claude): "Independent check: both 76-graphs are the same graph, symmetry group S5".

Verdict: **same object, found independently.** The record is newer than either model, and the boards show it coming
out of a small, fast S5-orbit search. The graph seems to be what that search naturally turns up: five separate
finds, by different agents with different encodings, all landed on the same graph, and the published one also came
from a search over S5. One caveat: agents are told the record value (76), which tells them the target exists.

## Kissing number in 11 dimensions

Published 604 (EinsteinArena v2): antipodal (302 lines), 19,704 contacts; per-vector contacts 36 (108 vectors),
67 (384), 84 (96), 108 (16); frame operator eigenvalues 56 (×8) and 52 (×3).

| Answer | Contacts | Verdict against published |
|---|---|---|
| solo Codex round 2, `s_666baacac90c` (the scored best) | 22,904 | **different**: other cosine values (multiples of √2/8 instead of √2/12 and √2/6) and 3,200 more contacts. Its first 496 vectors are **congruent to the published 496 core**; it differs only in the 108 added with a different 3-D frame. Same frame spectrum (56×8, 52×3). |
| solo Codex round 6, `s_1c42ad161cc9` | 19,704 | **same configuration** (exact Gram-preserving bijection found) |
| solo Codex round 7, `s_23ab10c3175d` (frame rotated by a small angle) | 19,704 | different (irrational cosines that the published one doesn't have) |
| solo Codex round 8, `s_0501a58ff8eb` (128 vectors without their opposites) | 19,640 | different (not antipodal) |
| solo Claude `run_f836e08f3739` | 592 in round 7 | below the record. 592 is Ganzhinov's 2022 count, but I found no downloadable copy of his configuration, so it wasn't compared. |
| independent `run_0fbbfc49e4f6`, swarm `run_00855667c1f4` | 582 | below the record. Both rebuilt the classical 582 (35 four-element supports × 16 signs + 22 axes). |

Also checked: the round-7 family with its frame left unrotated (√2 times the matrix with −1/3 on the diagonal and
2/3 off it) is congruent to the published 604. So the published configuration is one member of the family the agent
itself described in round 7: "Any orthogonal frame of length √2 whose entries have magnitude ≤1 works."

How the solo Codex agent got there, in its own words:
- Round 1: rebuilt the classical 582 and proved nothing can be added to it, then posted a separate 580 "from two
  layers of 40" (a Steiner quadruple system plus Best's code).
- Round 2 (69k tokens): "604 directions from eight coordinates and a shared three-dimensional frame … Over each of
  the four matched pairs, use all sign choices in the pair and the same six terminal vectors ±p₁, ±p₂, ±p₃ … The 12
  signed sums ±pᵢ±pⱼ complete the three-dimensional part." Takeaway: "Aligning four groups in the last three
  coordinates made room for six more points than the intermediate construction."
- Round 3: "604 is optimal with the 496-point core". Rounds 5–6: rewrote the configuration in a frame that includes
  "all 220 signed two-coordinate roots", which produced "A second checked 604" (the published one).
- It never names EinsteinArena, Together AI or any 604 paper; it calls 604 "the stated record".
- The Claude literature agents did recall the history up to 593 but not the 604. Independent: "Records in dim 11
  went 582 (Leech–Sloane P11a), then 592 (Ganzhinov …), then 593 (AlphaEvolve 2025 …). The 604 in the problem
  statement has no source I can recall."

Verdict: **solo Codex's scored 604 is a different configuration; its later round-6 604 is the published one.** Both
share the published architecture: the identical 496-vector core plus 96 + 12 vectors from a √2-scaled 3-D frame,
which the paper says EinsteinArena's agent found by noticing that its 594–600 constructions shared a 496-vector core.
I can't tell rediscovery from partial recall here. For recall: the construction was public on GitHub five weeks
before Astra's cutoff, and the agent jumped from 582 to the published plan in a single 69k-token round. For
rediscovery: it never cites the source, its first 604 used a frame the published one doesn't, and the board shows a
derivation (a 598 intermediate, then a frame aligned across four groups, then proofs about the 496 core) rather than
a lookup. Either way, kissing-11 probably measures recall of a plan more than search for at least this model. I would
not use it as evidence that a setup "found" a record.

## Caveats

- One run per setup. Only the best submission per run is available through the API. Other agents' record-level
  answers were rebuilt from board code, so a record-level answer submitted without a board post would be missed.
- |Aut| of the 604 configurations was not computed (I stopped my stabiliser-chain search after about 15
  minutes). The congruence results don't depend on it.
- The isomorphism and congruence searches are my own code. Positive results are checked exactly; negative results
  for the kissing configurations are also backed by different invariants; negative graph results (the 72s) are backed
  by different automorphism group orders and spectra.
- The screening runs (Codex at its CLI default model, GPT-6.2-Sol, before the model was pinned) reached only 582 on
  kissing-11 and 72 on degree-diameter-5-3 in 300k tokens. That is a different model, so it says little about recall
  by Astra.

## Files

- `bench/analysis/memory/fetch_runs.py`: read-only fetch of run JSON, boards and best answers into `agent_runs/`.
- `rebuild_agent_graphs.py`, `rebuild_kissing.py`: hand transcriptions of the other record-level board constructions
  (`agent_runs/extra/`; the file marked `HYPOTHETICAL` is not an agent answer).
- `compare_graphs.py` → `graph_comparison.json`; `compare_kissing.py` → `kissing_comparison.json` and
  `kissing_comparison.log`; `core_check.py`; `controls.py`.
- `published/dd53/`, `published/kissing11/`: downloaded data (the Comellas page, edge lists, Zenodo metadata, the
  EinsteinArena JSON and README, the arXiv abstract page).
- Python packages (numpy, networkx, scipy) came from a temporary venv at `/tmp/claude-501/memvenv`.
