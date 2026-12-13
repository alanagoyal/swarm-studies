#!/usr/bin/env python3
"""Naive baseline: the 220 roots of D11 (+-2 in two coordinates), plus all-(+-1) vectors whose
sign patterns form a greedy binary code with minimum distance 3, plus ~30 s of random greedy
additions from {-2,...,2}^11. A vector is added only if it makes an angle of at least 60
degrees with every vector already chosen. Standard library only.
Usage: python3 baseline.py [out.json]
"""
import itertools
import json
import random
import sys
import time

D = 11
rng = random.Random(0)
vecs, norms = [], []


def try_add(v):
    nv = sum(x * x for x in v)
    if nv == 0:
        return False
    for w, nw in zip(vecs, norms):
        s = sum(a * b for a, b in zip(v, w))
        if s > 0 and 4 * s * s > nv * nw:
            return False
    vecs.append(list(v))
    norms.append(nv)
    return True


for i, j in itertools.combinations(range(D), 2):
    for si in (2, -2):
        for sj in (2, -2):
            v = [0] * D
            v[i], v[j] = si, sj
            try_add(v)
for bits in itertools.product((1, -1), repeat=D):
    try_add(bits)
t0 = time.time()
while time.time() - t0 < 30:
    try_add([rng.randint(-2, 2) for _ in range(D)])

out = sys.argv[1] if len(sys.argv) > 1 else "candidate.json"
with open(out, "w") as f:
    json.dump({"vectors": vecs}, f)
print("score", len(vecs))
