# Degree-diameter problem, degree 6, diameter 3

**Goal:** maximize the number of vertices.

## The problem in plain English

Design a network where every node has at most 6 cables, yet any node can reach any other in at most 3 hops. How many nodes can such a network have? A simple counting argument (the Moore bound) says at most 187, but nobody knows the true answer. Score = number of nodes.

## Why it's interesting

This is one of the classic network-design tables (Comellas's degree-diameter table). Exoo's 111 stood for 16 years. Then in fall 2026 it moved three times in three months: 119, 120, and 126 (November 2026, Ryosuke Mizuno with Claude Code and ChatGPT, and found independently by Dharunish Yugeswardeenoo). AI-assisted researchers are setting these records right now.

## Exact definition and score

A simple undirected graph on vertices 0..n−1. Every vertex has degree ≤ 6, and every two vertices are at distance ≤ 3. **score = n.**

## Record

**126**. See `record.json`. The construction is a regular voltage cover of a 14-vertex multigraph with voltage group Z3 × Z3. `record/candidate.json` is the published adjacency list (`record/source/`) converted to our format.

## Candidate format

```json
{"n": 60, "edges": [[0, 1], [0, 2], ...]}
```

## Baseline

Random near-6-regular graphs, raising n until they stop having diameter ≤ 3: **47** (`baseline/`).
