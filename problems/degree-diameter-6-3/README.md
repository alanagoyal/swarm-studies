# degree-diameter problem, degree 6, diameter 3

**goal:** maximize the number of vertices.

## the problem in plain english

design a network where every node has at most 6 cables, yet any node can reach any other in at most 3 hops. how many nodes can such a network have? a simple counting argument (the moore bound) says at most 187, but nobody knows the true answer. score = number of nodes.

## why it's interesting

this is one of the classic network-design tables (comellas's degree-diameter table). exoo's 111 stood for 16 years. then in fall 2026 it moved three times in three months: 119, 120, and 126 (november 2026, ryosuke mizuno with claude code and chatgpt, and found independently by dharunish yugeswardeenoo). ai-assisted researchers are setting these records right now.

## exact definition and score

a simple undirected graph on vertices 0..n−1. every vertex has degree ≤ 6, and every two vertices are at distance ≤ 3. **score = n.**

## record

**126**. see `record.json`. the construction is a regular voltage cover of a 14-vertex multigraph with voltage group Z3 × Z3. `record/candidate.json` is the published adjacency list (`record/source/`) converted to our format.

## candidate format

```json
{"n": 60, "edges": [[0, 1], [0, 2], ...]}
```

## baseline

random near-6-regular graphs, raising n until they stop having diameter ≤ 3: **47** (`baseline/`).
