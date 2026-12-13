# Degree-diameter problem, degree 5, diameter 3

**Goal:** maximize the number of vertices.

## The problem in plain English

The same as degree-diameter-6-3, but each node has at most 5 cables: build the biggest network where any node reaches any other in at most 3 hops. The counting limit (Moore bound) is 106. Score = number of nodes.

## Why it's interesting

Exoo's 72-node network (1998) stood for 28 years. On 27 November 2026 Michel de Messieres found a 76-node network built from the symmetric group S5, using search programs written and run by Claude. The record is a week old as of writing.

## Exact definition and score

A simple undirected graph on vertices 0..n−1 with every degree ≤ 5 and every two vertices at distance ≤ 3. **score = n.**

## Record

**76**. See `record.json`.

## Candidate format

```json
{"n": 40, "edges": [[0, 1], [0, 2], ...]}
```

## Baseline

Random near-5-regular graphs: **34** (`baseline/`).
