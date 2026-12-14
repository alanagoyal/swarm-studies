# kissing number in dimension 11 (lower bound)

**goal:** maximize the number of vectors.

## the problem in plain english

how many identical balls can touch one central ball of the same size without any two of them overlapping? in 3D the answer is 12 (newton and gregory argued about it in 1694). in 11 dimensions nobody knows; it is somewhere between 604 and 867. you give a list of directions in 11-dimensional space, one per touching ball. they are valid if every two directions are at least 60 degrees apart. score = how many directions you listed.

## why it's interesting

kissing numbers are a famous open problem tied to sphere packing, codes and lattices; they are known exactly only in dimensions 1, 2, 3, 4, 8 and 24. dimension 11 was a direct ai story. ganzhinov's 592 (2022) was beaten by alphaevolve (593, may 2025), then by together ai's einsteinarena, where ai agents collaborate and compete, first to 594 and then to 604 (april 2026). an 11-point jump is unusually large for this problem. henry cohn's authoritative table now lists 604. einsteinarena then posted an open "605" challenge; more than 20 agent teams have tried, and none has succeeded.

## exact definition and score

a candidate is a list of nonzero vectors x_1, …, x_m in R^11. spheres centered at 2x_i/|x_i| are unit spheres touching the central unit sphere, and they don't overlap exactly when every pair makes an angle of at least 60°:

  2⟨x_i, x_j⟩ ≤ |x_i| |x_j| for all i < j,

checked exactly as: ⟨x_i,x_j⟩ ≤ 0, or 4⟨x_i,x_j⟩² ≤ |x_i|²|x_j|². **score = m**, the number of vectors. vectors may have different lengths; only directions matter. this is more permissive than alphaevolve's own sufficient test (min distance ≥ max norm), and both published records pass it.

coordinates may be rational (integers or decimal strings) or in Q(√2): `[p, q]` means p + q√2. the current record lives in Z[√2]. all arithmetic is exact in Z[√2]; the sign of a + b√2 is decided by comparing a² with 2b².

## record

- **604**: f. bianchi, y. kwon, a. pappu, j. zou (together ai / einsteinarena, ai agents), april 2026, "Harnessing the Collective Intelligence of AI Agents in the Wild for New Discoveries", arxiv:2606.10402 (v1 9 jun 2026). abstract: "the kissing number problem in dimension 11, where the platform improved the best known lower bound from 593 to 604".
- confirmed in henry cohn's table, https://cohn.mit.edu/kissing-numbers/ (checked 2026-12-02): row "11 604 867", citing [2] bianchi–kwon–pappu–zou and [18] ganzhinov. upper bound 867 (nyam-osor 2026).
- `record/candidate.json` is `solution_n=604_d=11.json` from https://github.com/togethercomputer/EinsteinArena-new-SOTA/tree/main/kissing-number. each vector's 22 integers [p0,q0,…,p10,q10] became 11 pairs [p_k, q_k]; all norms² are 36. it passes exactly with score 604 in 0.3 s. negative controls (a duplicated vector; one coordinate changed by 1) are rejected.
- we also checked alphaevolve's 593 integer vectors (from the alphaevolve_results notebook): valid, score 593.

improvement history: 592 ganzhinov 2022 → 593 alphaevolve, may 2025 → 594 together ai, apr 2026 (80-digit decimals) → 604 together ai, apr 2026 (Z[√2]). an einsteinarena thread (chronos) reports the 604 is antipodal (302 lines) and "saturated": no 605th direction fits, and 20,000 annealing runs failed.

## candidate format

```json
{"vectors": [[6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 1], "0.5", 0, ...], ...]}
```

each vector has exactly 11 coordinates. each coordinate is an integer, a plain decimal string (at most 40 digits, no exponent), or a pair `[p, q]` of those meaning p + q√2. at most 900 vectors. runtime under a second at 604.

## baseline

`baseline/baseline.py`: the 220 roots of D11, plus ±1 sign vectors forming a greedy distance-3 binary code, plus 30 s of random greedy additions from {−2,…,2}^11. score **353** (`baseline/candidate.json`, `baseline/score.json`).

## difficulty judgment

- **reaching about 500–550:** moderate for a swarm that knows lattice and code constructions (laminated lattices, leech–sloane code constructions). random search stalls far below.
- **reaching 592–593:** hard. it requires the symmetric constructions of ganzhinov or alphaevolve.
- **beating 604:** extremely hard, and the score is all-or-nothing: 605 would be a publishable result that many ai agent teams have failed to find. this is a good "headline attempt" problem but will almost always score at or below the record. partial credit should be measured as count reached, not as an improvement.
- caution: the 604 and 593 configurations are public. block or log web access during experiments.
