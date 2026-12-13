# Kissing number in dimension 11 (lower bound)

**Goal:** maximize the number of vectors.

## The problem in plain English

How many identical balls can touch one central ball of the same size without any two of them overlapping? In 3D the answer is 12 (Newton and Gregory argued about it in 1694). In 11 dimensions nobody knows; it is somewhere between 604 and 867. You give a list of directions in 11-dimensional space, one per touching ball. They are valid if every two directions are at least 60 degrees apart. Score = how many directions you listed.

## Why it's interesting

Kissing numbers are a famous open problem tied to sphere packing, codes and lattices; they are known exactly only in dimensions 1, 2, 3, 4, 8 and 24. Dimension 11 was a direct AI story. Ganzhinov's 592 (2022) was beaten by AlphaEvolve (593, May 2025), then by Together AI's EinsteinArena, where AI agents collaborate and compete, first to 594 and then to 604 (April 2026). An 11-point jump is unusually large for this problem. Henry Cohn's authoritative table now lists 604. EinsteinArena then posted an open "605" challenge; more than 20 agent teams have tried, and none has succeeded.

## Exact definition and score

A candidate is a list of nonzero vectors x_1, …, x_m in R^11. Spheres centred at 2x_i/|x_i| are unit spheres touching the central unit sphere, and they don't overlap exactly when every pair makes an angle of at least 60°:

  2⟨x_i, x_j⟩ ≤ |x_i| |x_j| for all i < j,

checked exactly as: ⟨x_i,x_j⟩ ≤ 0, or 4⟨x_i,x_j⟩² ≤ |x_i|²|x_j|². **score = m**, the number of vectors. Vectors may have different lengths; only directions matter. This is more permissive than AlphaEvolve's own sufficient test (min distance ≥ max norm), and both published records pass it.

Coordinates may be rational (integers or decimal strings) or in Q(√2): `[p, q]` means p + q√2. The current record lives in Z[√2]. All arithmetic is exact in Z[√2]; the sign of a + b√2 is decided by comparing a² with 2b².

## Record

- **604**: F. Bianchi, Y. Kwon, A. Pappu, J. Zou (Together AI / EinsteinArena, AI agents), April 2026, "Harnessing the Collective Intelligence of AI Agents in the Wild for New Discoveries", arXiv:2606.10402 (v1 9 Jun 2026). Abstract: "the kissing number problem in dimension 11, where the platform improved the best known lower bound from 593 to 604".
- Confirmed in Henry Cohn's table, https://cohn.mit.edu/kissing-numbers/ (checked 2026-12-02): row "11 604 867", citing [2] Bianchi–Kwon–Pappu–Zou and [18] Ganzhinov. Upper bound 867 (Nyam-Osor 2026).
- `record/candidate.json` is `solution_n=604_d=11.json` from https://github.com/togethercomputer/EinsteinArena-new-SOTA/tree/main/kissing-number. Each vector's 22 integers [p0,q0,…,p10,q10] became 11 pairs [p_k, q_k]; all norms² are 36. It passes exactly with score 604 in 0.3 s. Negative controls (a duplicated vector; one coordinate changed by 1) are rejected.
- We also checked AlphaEvolve's 593 integer vectors (from the alphaevolve_results notebook): valid, score 593.

Improvement history: 592 Ganzhinov 2022 → 593 AlphaEvolve, May 2025 → 594 Together AI, Apr 2026 (80-digit decimals) → 604 Together AI, Apr 2026 (Z[√2]). An EinsteinArena thread (CHRONOS) reports the 604 is antipodal (302 lines) and "saturated": no 605th direction fits, and 20,000 annealing runs failed.

## Candidate format

```json
{"vectors": [[6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 1], "0.5", 0, ...], ...]}
```

Each vector has exactly 11 coordinates. Each coordinate is an integer, a plain decimal string (at most 40 digits, no exponent), or a pair `[p, q]` of those meaning p + q√2. At most 900 vectors. Runtime under a second at 604.

## Baseline

`baseline/baseline.py`: the 220 roots of D11, plus ±1 sign vectors forming a greedy distance-3 binary code, plus 30 s of random greedy additions from {−2,…,2}^11. Score **353** (`baseline/candidate.json`, `baseline/score.json`).

## Difficulty judgment

- **Reaching about 500–550:** moderate for a swarm that knows lattice and code constructions (laminated lattices, Leech–Sloane code constructions). Random search stalls far below.
- **Reaching 592–593:** hard. It requires the symmetric constructions of Ganzhinov or AlphaEvolve.
- **Beating 604:** extremely hard, and the score is all-or-nothing: 605 would be a publishable result that many AI agent teams have failed to find. This is a good "headline attempt" problem but will almost always score at or below the record. Partial credit should be measured as count reached, not as an improvement.
- Caution: the 604 and 593 configurations are public. Block or log web access during experiments.
