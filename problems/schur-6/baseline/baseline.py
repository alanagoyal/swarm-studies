#!/usr/bin/env python3
"""Naive baseline for S(6): greedy colouring of 1, 2, 3, ..., stdlib only, ~50 s.

Colour x = 1, 2, 3, ... in order. x may go in part P if no a in P has x - a
in P (sum-free). First-fit (lowest allowed part) is tried once; afterwards
each x goes to a uniformly random allowed part. Stop at the first x with no
allowed part; N = x - 1. Keep the best N over restarts; write candidate.json.
Usage: python3 baseline.py [seconds] [seed]
"""
import json
import os
import random
import sys
import time

K = 6


def run(rng):
    masks = [0] * K           # bit c set iff c is in the part
    parts = [[] for _ in range(K)]
    x = 1
    while True:
        allowed = []
        for p in range(K):
            m = masks[p]
            # x is allowed if no a in part with x - a in part (and not 2a = x... covered: a = x - a)
            ok = True
            for a in parts[p]:
                if a > x - a:
                    break
                if m >> (x - a) & 1:
                    ok = False
                    break
            if ok:
                allowed.append(p)
        if not allowed:
            return x - 1, parts
        p = allowed[0] if rng is None else rng.choice(allowed)
        masks[p] |= 1 << x
        parts[p].append(x)
        x += 1


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 50.0
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    t0 = time.time()
    best_n, best = run(None)
    print("first-fit N =", best_n)
    tries = 0
    while time.time() - t0 < budget:
        n, parts = run(rng)
        tries += 1
        if n > best_n:
            best_n, best = n, parts
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "candidate.json")
    with open(out, "w") as f:
        json.dump({"parts": [p for p in best]}, f)
    print("best N =", best_n, "after", tries, "random restarts")


if __name__ == "__main__":
    main()
