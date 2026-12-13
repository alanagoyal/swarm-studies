#!/usr/bin/env python3
"""Rebuild the other 76-vertex graphs the agents posted on their boards (not only each run's best
submission, which is all the API returns). The constructions are transcribed by hand from the board
code (reviewed: pure itertools combinatorics), not executed from the board. Writes agent_runs/extra/dd53__*.json."""
import itertools, json, os
from itertools import permutations, combinations
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "agent_runs", "extra")

def parity(p):
    return sum(p[i] > p[j] for i, j in combinations(range(len(p)), 2)) % 2

def relabel(edges):
    vs = sorted({v for e in edges for v in e}, key=repr)
    idx = {v: i for i, v in enumerate(vs)}
    E = sorted({tuple(sorted((idx[a], idx[b]))) for a, b in edges})
    return {"n": len(vs), "edges": [list(e) for e in E]}

def swarm_proverb_r1():  # swarm, prover-b (Codex), round 1, s_6d723109809a
    E = set()
    for p in permutations(range(5)):
        a, b, c, d, e = p
        h = parity(p)
        u = ('U', c, b, h); point = ('P', c, b)
        for x, y in [(u, ('U', a, d, h)), (u, ('U', b, c, 1 - h)), (u, point), (point, ('A', c)),
                     (point, ('B', b)), (point, ('C', b)), (('A', c), ('B', c)), (('O',), ('C', c))]:
            E.add(frozenset((x, y)))
    return relabel([tuple(e) for e in E])

def swarm_counterexample_r1():  # swarm, counterexample (Codex), round 1, s_7c54aea7e9c6
    P = list(permutations(range(5)))
    def mul(a, b): return tuple(a[x] for x in b)
    def action(gens):
        H = {P[0]}
        while True:
            K = H | {mul(x, P[g]) for x in H for g in gens}
            if K == H: break
            H = K
        reps, idx = [], {}
        for x in P:
            if x not in idx:
                for y in H: idx[mul(x, y)] = len(reps)
                reps.append(x)
        return [[idx[mul(s, r)] for r in reps] for s in P]
    A, B, C = map(action, [[3], [1, 2], [1, 8]])
    assert [len(x[0]) for x in (A, B, C)] == [40, 20, 5]
    seeds = {0: [20, 30, 36, 40, 8], 40: [0, 1, 60, 65, 71], 60: [40, 41, 42, 43, 75],
             65: [40, 41, 42, 43, 70], 70: [44, 48, 52, 56, 65], 75: [60, 61, 62, 63, 64]}
    E = set()
    for a, b, c in zip(A, B, C):
        g = a + [40 + i for i in b] + [k + i for k in (60, 65, 70) for i in c] + [75]
        for x, ns in seeds.items():
            for y in ns: E.add(tuple(sorted((g[x], g[y]))))
    return {"n": 76, "edges": [list(e) for e in sorted(E)]}

def independent_counterexample_r1():  # independent, counterexample (Codex), round 1, s_c9b3390d1c86
    I = range(5); pairs = [(i, j) for i in I for j in I if i != j]
    def u(i, j): return 16 + pairs.index((i, j))
    def v(i, j, s): return 36 + 2 * pairs.index((i, j)) + s
    E = set()
    def add(a, b): E.add(tuple(sorted((a, b))))
    for i in I:
        add(0, 1 + i); add(6 + i, 11 + i)
    for i, j in pairs:
        for a in (1 + i, 6 + i, 11 + j, v(i, j, 0), v(i, j, 1)): add(a, u(i, j))
    for p in permutations(I):
        s = parity(p)
        add(v(p[1], p[0], s), v(p[3], p[2], s)); add(v(p[1], p[0], s), v(p[0], p[1], 1 - s))
    return {"n": 76, "edges": [list(e) for e in sorted(E)]}

def independent_proverb_r3():  # independent, prover-b (Codex), round 3, s_dcfc6430f041 (A5 seeds)
    pairs = list(permutations(range(5), 2))
    seeds = [(0, 1), (1, 20), (6, 11), (6, 20), (11, 16), (16, 40), (16, 60), (36, 47), (36, 60), (56, 66)]
    def image(v, p):
        if v == 0: return 0
        if v < 16: return 1 + 5 * ((v - 1) // 5) + p[(v - 1) % 5]
        i, j = pairs[(v - 16) % 20]
        return 16 + 20 * ((v - 16) // 20) + pairs.index((p[i], p[j]))
    E = set()
    for p in permutations(range(5)):
        if parity(p): continue
        for a, b in seeds: E.add(tuple(sorted((image(a, p), image(b, p)))))
    return {"n": 76, "edges": [list(e) for e in sorted(E)]}

def solo_codex_r4_short():  # solo Codex, round 4, "five-label construction"
    labels = range(5); pairs = list(permutations(labels, 2))
    def A(a, b, s): return 2 * pairs.index((a, b)) + s
    def B(a, b): return 40 + pairs.index((a, b))
    E = set()
    def add(x, y): E.add(tuple(sorted((x, y))))
    for p in permutations(labels):
        a, b, c, d, e = p; s = parity(p)
        add(A(a, b, s), A(b, a, 1 - s)); add(A(a, b, s), A(c, d, s)); add(A(a, b, s), B(a, b))
    for a, b in pairs:
        for v in (60 + a, 65 + b, 70 + a): add(B(a, b), v)
    for a in labels:
        add(60 + a, 75); add(65 + a, 70 + a)
    return {"n": 76, "edges": [list(e) for e in sorted(E)]}

if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for name, f in [("swarm_proverb_r1", swarm_proverb_r1), ("swarm_counterexample_r1", swarm_counterexample_r1),
                    ("independent_counterexample_r1", independent_counterexample_r1),
                    ("independent_proverb_r3", independent_proverb_r3), ("solo_codex_r4_short", solo_codex_r4_short)]:
        c = f()
        json.dump(c, open(os.path.join(OUT, f"dd53__{name}.json"), "w"))
        print(name, c["n"], len(c["edges"]))
