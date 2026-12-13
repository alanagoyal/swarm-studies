#!/usr/bin/env python3
"""Naive baseline: random restarts + hill climbing (move one point at a time) for ~40 seconds.

Points live in the right triangle x >= 0, y >= 0, x + y <= 1 and are kept on a grid of
multiples of 1e-9 so the final candidate is exact. Standard library only.
Usage: python3 baseline.py [out.json]
"""
import itertools
import json
import random
import sys
import time

n, G = 11, 10**9
rng = random.Random(0)


def rand_point():
    while True:
        x, y = rng.randrange(G + 1), rng.randrange(G + 1)
        if x + y <= G:
            return [x, y]


def score(p):
    return min(abs((b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]))
               for a, b, c in itertools.combinations(p, 3))


best, best_s = None, -1
t0 = time.time()
while time.time() - t0 < 40:
    p = [rand_point() for _ in range(n)]
    s = score(p)
    step = G // 10
    for it in range(3000):
        i = rng.randrange(n)
        old = p[i]
        q = [old[0] + rng.randint(-step, step), old[1] + rng.randint(-step, step)]
        if q[0] < 0 or q[1] < 0 or q[0] + q[1] > G:
            continue
        p[i] = q
        t = score(p)
        if t >= s:
            s = t
        else:
            p[i] = old
        if it % 300 == 299:
            step = max(1, step // 2)
    if s > best_s:
        best, best_s = [list(v) for v in p], s

out = sys.argv[1] if len(sys.argv) > 1 else "candidate.json"
with open(out, "w") as f:
    json.dump({"points": [[f"{x / G:.9f}", f"{y / G:.9f}"] for x, y in best]}, f, indent=1)
print("score", best_s / G**2)
