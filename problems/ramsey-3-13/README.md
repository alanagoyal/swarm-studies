# Ramsey R(3,13): biggest graph with no triangle and no 13 mutual strangers

**Goal:** maximize n (number of vertices).

## The problem in plain English

Build a network of n people where no three are all friends with each other (no triangle), and you can never pick 13 people who are all strangers to each other (no independent set of size 13). Make n as large as possible. A valid graph on n vertices proves the Ramsey number R(3,13) is at least n + 1.

## Why it's interesting, and why this one

- In March 2026 Google DeepMind researchers used AlphaEvolve, an LLM-driven code-evolution agent, to raise this bound from 60 to 61. The previous record had stood since 2015. So this is a problem an AI system has *just* moved. Can an agent team move it again?
- There is real room: the best proven upper bound is R(3,13) ≤ 68, so valid graphs might exist on up to 67 vertices. The record is 60.
- The checker is fast: a triangle check plus an independent-set search on about 60 vertices takes well under a second.
- Other candidates considered: R(4,6) (35-vertex record from 2012, McKay hosts the graphs) and R(5,6) (58-vertex record, Exoo 2023). R(3,13) won because it combines a fresh AI-made record, a wide gap to the upper bound and a cheap checker. The AlphaEvolve R(4,k) records have 138+ vertices, which makes exact independent-set checking slow in pure Python.

## Record

- **60 vertices** (so R(3,13) ≥ 61), Nagda, Raghavan & Thakurta, "Reinforced Generation of Combinatorial Structures: Ramsey Numbers", arXiv:2603.09172 (March 2026, v5 April 2026): "R(3, 13) is increased from 60 to 61".
- Confirmed in Radziszowski, *Small Ramsey Numbers*, EJC Dynamic Survey DS1 revision #18 (April 24, 2026), Table Ia: lower bound 61 [NaRT], upper bound 68 [GoeR1]. The previous record, 60 (a 59-vertex graph), was set by Kolodyazhny in 2015.
- `record/R(3, 13) >= 61.txt`: the authors' adjacency matrix, from https://github.com/google-research/google-research/tree/master/ramsey_number_bounds/improved_bounds. `record/candidate.json` is that matrix converted with `record/convert.py`. It passes `check.py` with score 60 (0.2 s). Its independence number is exactly 12, and its degrees are 10-12.

## Candidate format

```json
{"adjacency": ["0110...", "1010...", "..."]}
```

n strings, each of length n, made of `0`/`1`. Character j of row i is `1` if vertices i and j are joined. The matrix must be symmetric with `0` on the diagonal. Score = n. Graphs with more than 67 vertices are rejected immediately, because R(3,13) ≤ 68 proves none can be valid.

## Baseline

`baseline/baseline.py` uses the random triangle-free process: add edges in random order, skipping any edge that would close a triangle, then keep the graph if it has no independent 13-set; grow n after each success. With 50 s and seed 0 it reaches **45 vertices** (`baseline/candidate.json`). A cruder vertex-by-vertex greedy reached only 24.

## Difficulty judgment

- **95% of record (57 vertices):** plausible but hard. The gap from the naive 45 to 57 needs structured constructions (circulant or Cayley graphs, then local search). This is exactly the kind of search that held the record at 59 vertices from 2015 to 2026.
- **Beating 60:** a long shot, but the most plausible "beat the record" Ramsey cell we know. It was improved this year by an AI search, the upper bound leaves 7 vertices of room, and AlphaEvolve's other cells (R(4,15), R(4,21)) kept moving after the paper.
- Caution: the record graph is public on GitHub. The experiment should block or log web access.
