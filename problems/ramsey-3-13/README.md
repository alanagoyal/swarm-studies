# ramsey R(3,13): biggest graph with no triangle and no 13 mutual strangers

**goal:** maximize n (number of vertices).

## the problem in plain english

build a network of n people where no three are all friends with each other (no triangle), and you can never pick 13 people who are all strangers to each other (no independent set of size 13). make n as large as possible. a valid graph on n vertices proves the ramsey number R(3,13) is at least n + 1.

## why it's interesting, and why this one

- in march 2026 google deepmind researchers used alphaevolve, an llm-driven code-evolution agent, to raise this bound from 60 to 61. the previous record had stood since 2015. so this is a problem an ai system has *just* moved. can an agent team move it again?
- there is real room: the best proven upper bound is R(3,13) ≤ 68, so valid graphs might exist on up to 67 vertices. the record is 60.
- the checker is fast: a triangle check plus an independent-set search on about 60 vertices takes well under a second.
- other candidates considered: R(4,6) (35-vertex record from 2012, mckay hosts the graphs) and R(5,6) (58-vertex record, exoo 2023). R(3,13) won because it combines a fresh ai-made record, a wide gap to the upper bound and a cheap checker. the alphaevolve R(4,k) records have 138+ vertices, which makes exact independent-set checking slow in pure python.

## record

- **60 vertices** (so R(3,13) ≥ 61), nagda, raghavan & thakurta, "Reinforced Generation of Combinatorial Structures: Ramsey Numbers", arxiv:2603.09172 (march 2026, v5 april 2026): "R(3, 13) is increased from 60 to 61".
- confirmed in radziszowski, *small ramsey numbers*, ejc dynamic survey DS1 revision #18 (april 24, 2026), table ia: lower bound 61 [nart], upper bound 68 [goer1]. the previous record, 60 (a 59-vertex graph), was set by kolodyazhny in 2015.
- `record/R(3, 13) >= 61.txt`: the authors' adjacency matrix, from https://github.com/google-research/google-research/tree/master/ramsey_number_bounds/improved_bounds. `record/candidate.json` is that matrix converted with `record/convert.py`. it passes `check.py` with score 60 (0.2 s). its independence number is exactly 12, and its degrees are 10-12.

## candidate format

```json
{"adjacency": ["0110...", "1010...", "..."]}
```

n strings, each of length n, made of `0`/`1`. character j of row i is `1` if vertices i and j are joined. the matrix must be symmetric with `0` on the diagonal. score = n. graphs with more than 67 vertices are rejected immediately, because R(3,13) ≤ 68 proves none can be valid.

## baseline

`baseline/baseline.py` uses the random triangle-free process: add edges in random order, skipping any edge that would close a triangle, then keep the graph if it has no independent 13-set; grow n after each success. with 50 s and seed 0 it reaches **45 vertices** (`baseline/candidate.json`). a cruder vertex-by-vertex greedy reached only 24.

## difficulty judgment

- **95% of record (57 vertices):** plausible but hard. the gap from the naive 45 to 57 needs structured constructions (circulant or cayley graphs, then local search). this is exactly the kind of search that held the record at 59 vertices from 2015 to 2026.
- **beating 60:** a long shot, but the most plausible "beat the record" ramsey cell we know. it was improved this year by an ai search, the upper bound leaves 7 vertices of room, and alphaevolve's other cells (R(4,15), R(4,21)) kept moving after the paper.
- caution: the record graph is public on github. the experiment should block or log web access.
