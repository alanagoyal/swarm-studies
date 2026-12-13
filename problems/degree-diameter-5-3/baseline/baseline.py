#!/usr/bin/env python3
"""Naive baseline for degree-diameter (5, 3): random graphs, stdlib only, ~50 s.

For a target size n, build a random graph by adding random edges between vertices of degree < 5
(random greedy near-5-regular graph), then test diameter <= 3. Start at n = 20 and raise n after
each success; keep the largest valid graph found. Write candidate.json.
Usage: python3 baseline.py [seconds] [seed]
"""
import json
import random
import sys
import time


def random_graph(n, rng):
    adj = [set() for _ in range(n)]
    open_ = list(range(n))
    for _ in range(20 * n):
        if len(open_) < 2:
            break
        u, v = rng.sample(open_, 2)
        if v in adj[u]:
            continue
        adj[u].add(v); adj[v].add(u)
        open_ = [x for x in open_ if len(adj[x]) < 5]
    return adj


def diam_ok(adj):
    n = len(adj)
    for s in range(n):
        seen = {s}; fr = [s]
        for _ in range(3):
            fr = [w for u in fr for w in adj[u] if w not in seen and not seen.add(w)]
        if len(seen) < n:
            return False
    return True


def main():
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 50
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    end = time.time() + secs
    best, n, tries = None, 20, 0
    while time.time() < end:
        adj = random_graph(n, rng)
        tries += 1
        if diam_ok(adj):
            best, n, tries = adj, n + 1, 0
        elif tries > 200:
            break
    edges = sorted({(min(u, v), max(u, v)) for u in range(len(best)) for v in best[u]})
    json.dump({"n": len(best), "edges": [list(e) for e in edges]}, open("candidate.json", "w"))
    print(len(best))


if __name__ == "__main__":
    main()
