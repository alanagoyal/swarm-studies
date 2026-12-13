#!/usr/bin/env python3
"""Naive baseline for R(5,5): random greedy vertex extension, stdlib only, ~50 s.

Grow a graph one vertex at a time. For each new vertex, try random neighbour
sets (each existing vertex joined with probability 1/2) until one creates no
K5 and no independent 5-set; give up after a fixed number of tries and restart.
Keeps the largest graph found and writes it to candidate.json.
Usage: python3 baseline.py [seconds] [seed]
"""
import json
import os
import random
import sys
import time

S = T = 5


def has_clique(adj, P, k):
    """Is there a k-clique inside vertex set P (bitset)?"""
    if k == 0:
        return True
    if P.bit_count() < k:
        return False
    while P:
        low = P & -P
        v = low.bit_length() - 1
        P &= ~low
        if has_clique(adj, P & adj[v], k - 1):
            return True
    return False


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 50.0
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    t0 = time.time()
    best = []
    while time.time() - t0 < budget:
        adj, cadj = [], []   # graph and complement as bitsets
        while time.time() - t0 < budget:
            n = len(adj)
            full = (1 << n) - 1
            ok = False
            for _ in range(2000):
                N = 0
                for u in range(n):
                    if rng.random() < 0.5:
                        N |= 1 << u
                if has_clique(adj, N, S - 1) or has_clique(cadj, full & ~N, T - 1):
                    continue
                ok = True
                break
            if not ok:
                break
            for u in range(n):
                if N >> u & 1:
                    adj[u] |= 1 << n
                else:
                    cadj[u] |= 1 << n
            adj.append(N)
            cadj.append(full & ~N)
        if len(adj) > len(best):
            best = list(adj)
    n = len(best)
    rows = ["".join("1" if best[i] >> j & 1 else "0" for j in range(n)) for i in range(n)]
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "candidate.json")
    with open(out, "w") as f:
        json.dump({"adjacency": rows}, f, indent=1)
    print("best n =", n)


if __name__ == "__main__":
    main()
