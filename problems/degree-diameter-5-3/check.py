#!/usr/bin/env python3
"""Checker for the degree-diameter problem with maximum degree 5 and diameter 3.

Candidate: {"n": N, "edges": [[u, v], ...]} with vertices 0..N-1. Valid when the graph is simple
(no loops, no repeated edges), every vertex has degree at most 5, and every two vertices are joined
by a path of at most 3 edges (diameter <= 3, which also forces the graph to be connected).
Score (larger is better) = N, the number of vertices.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid", "score", "reason"}; exits 0 if valid, 1 otherwise. Python 3 standard library only.
"""
import json
import os
import sys

MAX_DEG, MAX_DIAM = 5, 3
MAX_N = 120            # the Moore bound for (5, 3) is 106
MAX_BYTES = 2_000_000


def result(valid, score, reason):
    print(json.dumps({"valid": valid, "score": score, "reason": reason}))
    sys.exit(0 if valid else 1)


def _reject_constant(name):
    raise ValueError("non-finite number %s not allowed" % name)


def load(path):
    try:
        size = os.path.getsize(path)
    except OSError as e:
        result(False, None, "cannot read file: %s" % e)
    if size > MAX_BYTES:
        result(False, None, "file too large (%d bytes > %d)" % (size, MAX_BYTES))
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f, parse_constant=_reject_constant)
    except RecursionError:
        result(False, None, "JSON nested too deeply")
    except (ValueError, UnicodeDecodeError, OSError) as e:
        result(False, None, "invalid JSON: %s" % str(e)[:200])


def is_int(x):
    return type(x) is int


def main():
    if len(sys.argv) != 2:
        result(False, None, "usage: check.py candidate.json")
    c = load(sys.argv[1])
    if not isinstance(c, dict) or not is_int(c.get("n")) or not isinstance(c.get("edges"), list):
        result(False, None, 'expected {"n": integer, "edges": [[u, v], ...]}')
    n, edges = c["n"], c["edges"]
    if not 1 <= n <= MAX_N:
        result(False, None, "n must be between 1 and %d" % MAX_N)
    adj = [set() for _ in range(n)]
    for e in edges:
        if not isinstance(e, list) or len(e) != 2 or not all(is_int(v) for v in e):
            result(False, None, "each edge must be a pair of integers: %s" % json.dumps(e)[:80])
        u, v = e
        if not (0 <= u < n and 0 <= v < n):
            result(False, None, "edge %s uses a vertex outside 0..%d" % (e, n - 1))
        if u == v:
            result(False, None, "loop at vertex %d" % u)
        if v in adj[u]:
            result(False, None, "repeated edge %s" % e)
        adj[u].add(v)
        adj[v].add(u)
    for u in range(n):
        if len(adj[u]) > MAX_DEG:
            result(False, None, "vertex %d has degree %d > %d" % (u, len(adj[u]), MAX_DEG))
    for s in range(n):
        dist = {s: 0}
        frontier = [s]
        for d in range(1, MAX_DIAM + 1):
            nxt = []
            for u in frontier:
                for w in adj[u]:
                    if w not in dist:
                        dist[w] = d
                        nxt.append(w)
            frontier = nxt
        if len(dist) < n:
            far = next(v for v in range(n) if v not in dist)
            result(False, None, "vertices %d and %d are more than %d steps apart" % (s, far, MAX_DIAM))
    result(True, n, "valid graph on %d vertices with max degree %d and diameter <= %d" % (n, max(len(a) for a in adj), MAX_DIAM))


if __name__ == "__main__":
    main()
