#!/usr/bin/env python3
"""Rebuild the other 604-point configurations solo Codex posted (rounds 6, 7, 8), transcribed by hand from
the board code (construction part only; pure itertools). Writes agent_runs/extra/k11__*.json in the checker format.
Also writes one hypothetical family member (round-7 family with an unrotated frame), marked as not an agent answer."""
import json, os
from itertools import combinations, product
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "agent_runs", "extra")

def r6():  # s_1c42ad161cc9
    def canon(v): return v if next(x for x in v if x) > 0 else tuple(-x for x in v)
    def node(c, v): return tuple(c) + tuple(v)
    def perm(v, p, q, flip, neg):
        c = [-1] * 3
        for i, x in enumerate(v[:3]): c[p[i]] = x ^ neg if x >= 0 else -1
        t = list(v[3:]); t[1] *= (-1 if flip ^ neg else 1)
        for i, x in enumerate(v[5:]): t[2 + q[i]] = x
        return node(c, canon(tuple(t)))
    G = [(p, q, f, n) for p, q, f in [((0,1,2),(0,1,2),0),((0,2,1),(2,1,0),1),((1,0,2),(1,0,2),1),((1,2,0),(2,0,1),0),((2,0,1),(1,2,0),0),((2,1,0),(0,2,1),1)] for n in [0, 1]]
    def orbit(v): return sorted({perm(v, *g) for g in G})
    seeds = [(-1,0,0,6,-6,-2,4,4),(-1,0,0,6,-6,2,-4,-4),(-1,0,1,6,6,-4,2,-4),(-1,0,1,6,6,4,-2,4),(0,0,1,0,0,4,4,-2)]
    P = []
    for i, j in combinations(range(11), 2):
        for a, b in product([-12, 12], repeat=2):
            z = [0] * 11; z[i] = a; z[j] = b; P.append(z)
    for x in seeds:
        for p in orbit(x):
            cols = [[(0, 0)] if c < 0 else [(s, s * (-1) ** c) for s in (-6, 6)] for c in p[:3]]
            for s in [-1, 1]:
                tail = [(s * a if abs(a) == 6 else [0, s * a]) if a else 0 for a in p[3:]]
                for f in product(*cols): P.append(list(sum(f, ())) + tail)
    assert len(P) == 604
    return P

def r7(rot=True):  # s_23ab10c3175d (rot=True); rot=False is a hypothetical unrotated family member
    d = 3 * 10001 if rot else 3
    M = [[(-1 if i == j else 2) for j in range(3)] for i in range(3)]
    Q = [(9999*a + 200*b, -200*a + 9999*b, 10001*c) for a, b, c in M] if rot else [tuple(r) for r in M]
    P = []
    def vec(indices, values, tail=(0, 0, 0), irr=False):
        x = [0] * 8
        for i, v in zip(indices, values): x[i] = v * d
        P.append(x + [([0, w] if w else 0) if irr else w * d for w in tail])
    for i in range(8):
        for s in (-2, 2): vec([i], [s])
    for i, j in combinations(range(4), 2):
        for s in product((-1, 1), repeat=4): vec((i, i+4, j, j+4), s)
    for i in range(8):
        for O, k in [((0,1,6),0),((0,1,2),1+i%2),((0,2,5),2-i%2)]:
            for a in (-1, 1):
                t = [0] * 3; t[k] = a
                for s in product((-1, 1), repeat=3): vec([(i + j) % 8 for j in O], s, t)
    for i in range(4):
        for p in Q:
            for a in (-1, 1):
                for s in product((-1, 1), repeat=2): vec([i, i+4], s, [a * j for j in p], True)
    for p, q in combinations(Q, 2):
        for a, b in product((-1, 1), repeat=2): vec([], [], [a*u + b*v for u, v in zip(p, q)], True)
    assert len(P) == 604
    return P

def r8():  # s_0501a58ff8eb
    E = [(x, x ^ (1 << j)) for j in range(4) for x in range(16) if not x >> j & 1]
    F = []
    for j, k in combinations(range(4), 2):
        for x in range(16):
            if x & ((1 << j) | (1 << k)): continue
            F.append(tuple(E.index(e) for e in [(x, x ^ 1 << j), (x, x ^ 1 << k), (x ^ 1 << j, x ^ 1 << j ^ 1 << k), (x ^ 1 << k, x ^ 1 << j ^ 1 << k)]))
    def match(cover=0, used=(), hit=set()):
        if cover == 65535: yield used; return
        x = next(i for i in range(16) if not cover >> i & 1)
        for i, (a, b) in enumerate(E):
            if x not in (a, b) or (cover >> a | cover >> b) & 1: continue
            ff = {j for j, f in enumerate(F) if i in f}
            if not ff & hit: yield from match(cover | 1 << a | 1 << b, used + (i,), hit | ff)
    M = list(match())
    K = [M[0]] + [m for m in M if set(m).isdisjoint(M[0])]
    assert len(K) == 4 and len(set().union(*map(set, K))) == 32
    vtx = []
    for i, j in combinations(range(11), 2):
        for a, b in product((-6, 6), repeat=2):
            z = [0] * 11; z[i] = a; z[j] = b; vtx.append(z)
    def mk(e, axis, sg):
        i, j = E[e]; k = (i ^ j).bit_length() - 1
        tail = [[0, sg * (-1 if l == axis else 2)] for l in range(3)]
        for signs in product((-3, 3), repeat=3):
            st = iter(signs); z = []
            for h in range(4):
                if h == k: z.extend([0, 0])
                else:
                    a = next(st); z.extend((a, (-1 if i >> h & 1 else 1) * a))
            vtx.append(z + tail)
    for ix, axis, signs in [(0,0,(1,)),(1,0,(-1,)),(2,1,(-1,1)),(3,2,(-1,1))]:
        for e in K[ix]:
            for s in signs: mk(e, axis, s)
    assert len(vtx) == 604
    return vtx

if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for name, P in [("solo_codex_r6_s_1c42ad161cc9", r6()), ("solo_codex_r7_s_23ab10c3175d", r7(True)),
                    ("solo_codex_r8_s_0501a58ff8eb", r8()), ("HYPOTHETICAL_r7_family_unrotated_frame", r7(False))]:
        json.dump({"vectors": P}, open(os.path.join(OUT, f"k11__{name}.json"), "w"))
        print(name, len(P))
