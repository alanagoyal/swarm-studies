#!/usr/bin/env python3
"""Naive baseline: random local search over 50-step functions with integer heights.

Starts from a constant function (score exactly 2) and keeps random single-step height
changes that do not increase 2N * max(a*a) / (sum a)^2. Standard library only; ~40 seconds.
Usage: python3 baseline.py [out.json]
"""
import json
import random
import sys
import time
from fractions import Fraction

N = 50
rng = random.Random(0)


def score(a):
    m = 0
    for k in range(2 * N - 1):
        s = 0
        for i in range(max(0, k - N + 1), min(N, k + 1)):
            s += a[i] * a[k - i]
        if s > m:
            m = s
    return Fraction(2 * N * m, sum(a) ** 2)


a = [1000] * N
cur = score(a)
t0 = time.time()
while time.time() - t0 < 40:
    i = rng.randrange(N)
    old = a[i]
    a[i] = max(0, old + rng.randint(-200, 200))
    if sum(a) == 0:
        a[i] = old
        continue
    v = score(a)
    if v <= cur:
        cur = v
    else:
        a[i] = old

out = sys.argv[1] if len(sys.argv) > 1 else "candidate.json"
with open(out, "w") as f:
    json.dump({"values": a}, f)
print("score", float(cur))
