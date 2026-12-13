#!/usr/bin/env python3
"""Naive baseline for R(3,13): the random triangle-free process, stdlib only, ~50 s.

For a given n, add the edges of K_n in random order, skipping any edge that
would close a triangle; the result is a random maximal triangle-free graph.
Accept it if it has no independent set of size 13. Start at n = 30 and move
to n + 1 after each success. Writes the largest valid graph to candidate.json.
Usage: python3 baseline.py [seconds] [seed]
"""
import json
import os
import random
import sys
import time

T = 13


def find_clique(adj, P, k):
    """Is there a k-clique inside bitset P? Greedy-colouring branch and bound."""
    if k == 0:
        return True
    if P.bit_count() < k:
        return False
    order = []
    c = 0
    U = P
    while U:
        c += 1
        Q = U
        while Q:
            low = Q & -Q
            v = low.bit_length() - 1
            Q &= ~low
            Q &= ~adj[v]
            U &= ~low
            order.append((v, c))
    for v, c in reversed(order):
        if c < k:
            return False
        if find_clique(adj, P & adj[v], k - 1):
            return True
        P &= ~(1 << v)
    return False


def triangle_free_process(n, rng):
    adj = [0] * n
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for i, j in pairs:
        if not (adj[i] & adj[j]):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return adj


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 50.0
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    t0 = time.time()
    n, best = 30, []
    while time.time() - t0 < budget:
        adj = triangle_free_process(n, rng)
        full = (1 << n) - 1
        comp = [(full & ~adj[i]) & ~(1 << i) for i in range(n)]
        if not find_clique(comp, full, T):
            best = adj
            n += 1
    n = len(best)
    rows = ["".join("1" if best[i] >> j & 1 else "0" for j in range(n)) for i in range(n)]
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "candidate.json")
    with open(out, "w") as f:
        json.dump({"adjacency": rows}, f, indent=1)
    print("best n =", n)


if __name__ == "__main__":
    main()
