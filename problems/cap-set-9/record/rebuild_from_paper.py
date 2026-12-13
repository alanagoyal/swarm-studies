#!/usr/bin/env python3
"""Independent rebuild of the 1104-cap from the text of Holden, arXiv:2611.19543v1,
Section 2 (Hill ingredients, Calderbank-Fishburn 236-cap, reflection lift, eq. (2)).
Coordinates (t, z1..z4, v1..v4), values mod 3 with 2 = -1, matching cap1104.csv.

Usage: python3 rebuild_from_paper.py [cap1104.csv]  (compares with the CSV if given)
"""
import csv
import itertools
import sys

D = ["123", "124", "135", "146", "156", "236", "245", "256", "345", "346"]


def signings(supports, n=6):
    out = set()
    for s in supports:
        idx = [int(c) - 1 for c in s]
        for signs in itertools.product((1, 2), repeat=len(idx)):
            v = [0] * n
            for i, sg in zip(idx, signs):
                v[i] = sg
            out.add(tuple(v))
    return out


def prod_sign(v):  # product of +-1 entries (2 = -1)
    return 1 if sum(1 for x in v if x == 2) % 2 == 0 else 2


Q1 = {v for v in itertools.product((1, 2), repeat=6) if prod_sign(v) == 1}
H = signings(D) | Q1
Dc = ["".join(c for c in "123456" if c not in s) for s in D]
Hp = signings(Dc) | Q1
E6 = set()
for i in range(6):
    for s in (1, 2):
        v = [0] * 6
        v[i] = s
        E6.add(tuple(v))
K236 = {(1,) + v for v in H} | {(0,) + v for v in E6} | {(2,) + v for v in Hp}
assert len(H) == 112 and len(Hp) == 112 and len(K236) == 236

E = set()
for i in range(4):
    for s in (1, 2):
        z = [0] * 4
        z[i] = s
        E.add(tuple(z))
F = []
for i in range(4):
    F.append({z for z in itertools.product(range(3), repeat=4)
              if z[i] == 0 and all(z[j] != 0 for j in range(4) if j != i)})
d = [(1, 0), (0, 1), (1, 1), (1, 2)]

K = set()
for p in K236:  # p = (t, x1..x6); v = x1..x4, q = (x5, x6)
    t, v, q = p[0], p[1:5], p[5:7]
    if q == (0, 0):
        for z in E:
            K.add((t,) + z + v)
    for i in range(4):
        if q == d[i]:
            for z in F[i]:
                K.add((t,) + z + v)
print("rebuilt size", len(K))
if len(sys.argv) > 1:
    rows = list(csv.reader(open(sys.argv[1], newline="")))[1:]
    S = {tuple(int(x) for x in r) for r in rows}
    print("identical to CSV:", S == K)
