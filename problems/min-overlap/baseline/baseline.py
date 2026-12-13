#!/usr/bin/env python3
"""Naive baseline: random local search over 40-step functions with heights k/1000.

Moves shift mass between two steps (keeping the total exactly N/2) and are kept when the
largest overlap does not get worse. Standard library only; runs ~40 seconds.
Usage: python3 baseline.py [out.json]
"""
import json
import random
import sys
import time

N, D = 40, 1000
rng = random.Random(0)


def max_overlap(a):
    b = [D - x for x in a]
    best = 0
    for k in range(-(N - 1), N):
        s = 0
        for i in range(max(0, -k), min(N, N - k)):
            s += a[i] * b[i + k]
        if s > best:
            best = s
    return best


# start from h = 1/2 everywhere (sum is exactly N/2)
a = [D // 2] * N
cur = max_overlap(a)
t0 = time.time()
step = 100
while time.time() - t0 < 40:
    i, j = rng.randrange(N), rng.randrange(N)
    if i == j:
        continue
    d = rng.randint(1, step)
    if a[i] + d > D or a[j] - d < 0:
        continue
    a[i] += d
    a[j] -= d
    v = max_overlap(a)
    if v <= cur:
        cur = v
    else:
        a[i] -= d
        a[j] += d
    if rng.random() < 0.001:
        step = max(1, step * 9 // 10)

out = sys.argv[1] if len(sys.argv) > 1 else "candidate.json"
with open(out, "w") as f:
    json.dump({"denominator": D, "values": a}, f)
print("score", 2 * cur / (N * D * D))
