#!/usr/bin/env python3
"""Is solo Codex's first 604 (round 2) the published core of 496 vectors plus a different 108-point frame extension?
Compares the first 496 vectors (axes, tetrads, triples, in construction order) of the round-2 answer and of the
round-7 family with the unrotated frame (which is congruent to the published 604), and lists the 108 others."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from compare_kissing import load, gram, cos_keys, Refiner, find_iso
def sub(path, idx):
    P, Q = load(path); return P[idx], Q[idx]
best = os.path.join(HERE, "agent_runs/sb-kissing-11__solo-codex__run_b4f2d2578c5b.best.json")
hyp = os.path.join(HERE, "agent_runs/extra/k11__HYPOTHETICAL_r7_family_unrotated_frame.json")
P, Q = load(best)
print("round-2 answer: last 108 vectors use sqrt2 or the tail coordinates:", int(sum(1 for i in range(496, 604) if any(Q[i]) or any(P[i][8:]))), "of 108")
print("round-2 answer: first 496 vectors with any sqrt2 part:", int(sum(1 for i in range(496) if any(Q[i]))))
idx = list(range(496))
mats = []
allk = {}
for path in (best, hyp):
    p, q = sub(path, idx); A, B = gram(p, q); C, inv = cos_keys(A, B)
    remap = np.array([allk.setdefault(inv[i], len(allk)) for i in range(len(inv))]); mats.append(remap[C])
n = 496
r = find_iso(Refiner(mats, len(allk)), np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64), mats[0], mats[1], [200000])
print("first 496 of round-2 answer congruent to first 496 of the published-equivalent configuration:", r is not None)
