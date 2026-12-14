# ramsey R(5,5): biggest party with no 5 friends and no 5 strangers

**goal:** maximize n (number of vertices).

## the problem in plain english

picture a party where every pair of guests are either friends or strangers. build the largest party you can where no 5 guests are all friends with each other and no 5 guests are all strangers to each other. in graph terms: a graph on n vertices with no 5-clique and no independent set of size 5. a valid graph on n vertices proves the ramsey number R(5,5) is at least n + 1.

## why it's interesting

R(5,5) is the most famous open small ramsey number. erdős joked that if aliens demanded its value we should put every computer on earth to work on it. it is known only that 43 ≤ R(5,5) ≤ 46; the upper bound came down from 49 (mckay & radziszowski, 1997) to 48 (2016) and then 46 (2023), the last two by angeltveit & mckay after huge computations.

## record

- **42 vertices** (so R(5,5) ≥ 43), geoffrey exoo, 1989. unchanged for 37 years.
- sources: brendan mckay's ramsey graph page, https://users.cecs.anu.edu.au/~bdm/data/ramsey.html ("Geoffrey Exoo found several Ramsey(5,5,42)-graphs in 1989."), and radziszowski, *small ramsey numbers*, ejc dynamic survey DS1 revision #18 (april 24, 2026), table ia: lower bound 43, upper bound 46.
- mckay and radziszowski found 656 such 42-vertex graphs and conjecture there are no others and none larger, i.e. that R(5,5) = 43 and 42 is optimal.
- `record/r55_42some.g6`: mckay's file of 328 of these graphs (the other 328 are their complements). `record/candidate.json` is the first one, converted with `record/convert.py`. it passes `check.py` with score 42 (as do all 328).

## candidate format

```json
{"adjacency": ["0110...", "1010...", "..."]}
```

n strings, each of length n, made of `0`/`1`. character j of row i is `1` if vertices i and j are joined. the matrix must be symmetric with `0` on the diagonal. score = n. graphs with more than 45 vertices are rejected immediately: the proven upper bound R(5,5) ≤ 46 means none can be valid.

`python3 check.py candidate.json` prints `{"valid": ..., "score": ..., "reason": ...}`. it uses a bitset branch-and-bound clique search and runs in well under a second on 42-45 vertices.

## baseline

`baseline/baseline.py` (random greedy: add vertices one at a time with random edges, retry, restart; 50 s, seed 0) reaches **27 vertices** (`baseline/candidate.json`). a textbook construction, the paley graph on 37 vertices, gives 37.

## difficulty judgment

- **95% of record (40 vertices):** plausible for a strong team that writes a real local search (simulated annealing or tabu search counting 5-cliques and 5-independent sets). exoo found 42 with heuristics in 1989, and good searches today can reach 40-42.
- **beating 42:** very unlikely. decades of search and a strong conjecture say 42 is optimal. a 43-vertex graph would be major news.
- useful as a "can the team reach the known frontier" problem, not a "can it beat the record" problem.
- caution: the record graphs are publicly downloadable. agents with web access could copy them, so the experiment should block or log web access.
