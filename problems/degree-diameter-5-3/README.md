# degree-diameter problem, degree 5, diameter 3

**goal:** maximize the number of vertices.

## the problem in plain english

the same as degree-diameter-6-3, but each node has at most 5 cables: build the biggest network where any node reaches any other in at most 3 hops. the counting limit (moore bound) is 106. score = number of nodes.

## why it's interesting

exoo's 72-node network (1998) stood for 28 years. on 27 november 2026 michel de messieres found a 76-node network built from the symmetric group S5, using search programs written and run by claude. the record is a week old as of writing.

## exact definition and score

a simple undirected graph on vertices 0..n−1 with every degree ≤ 5 and every two vertices at distance ≤ 3. **score = n.**

## record

**76**. see `record.json`.

## candidate format

```json
{"n": 40, "edges": [[0, 1], [0, 2], ...]}
```

## baseline

random near-5-regular graphs: **34** (`baseline/`).
