#!/usr/bin/env python3
"""Naive baseline for snake-in-the-box in dimension 9: random greedy walks, ~50 s.

Start at corner 0. Repeatedly step to a uniformly random neighbouring corner
that is not on the path and not adjacent to any path corner other than the
current end; stop when stuck. Keep the longest walk over restarts.
Writes candidate.json. Usage: python3 baseline.py [seconds] [seed]
"""
import json
import os
import random
import sys
import time

DIM = 9


def walk(rng):
    path = [0]
    # count of path corners adjacent to each corner, and membership
    on = bytearray(1 << DIM)
    touch = bytearray(1 << DIM)
    on[0] = 1
    for k in range(DIM):
        touch[1 << k] += 1
    while True:
        v = path[-1]
        # allowed next corners: not on path and touched only by v
        opts = [v ^ (1 << k) for k in range(DIM)
                if not on[v ^ (1 << k)] and touch[v ^ (1 << k)] == 1]
        if not opts:
            return path
        u = rng.choice(opts)
        on[u] = 1
        path.append(u)
        for k in range(DIM):
            touch[u ^ (1 << k)] += 1


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 50.0
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    t0 = time.time()
    best = [0]
    tries = 0
    while time.time() - t0 < budget:
        p = walk(rng)
        tries += 1
        if len(p) > len(best):
            best = p
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "candidate.json")
    with open(out, "w") as f:
        json.dump({"path": [format(x, "0%db" % DIM) for x in best]}, f, indent=1)
    print("best edges =", len(best) - 1, "after", tries, "random walks")


if __name__ == "__main__":
    main()
