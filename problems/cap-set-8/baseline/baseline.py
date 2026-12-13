#!/usr/bin/env python3
"""Naive baseline for cap sets in F_3^8: random-order greedy, stdlib only, ~50 s.

Shuffle all 3^8 points, add each point unless it would complete a line with
two points already chosen, and keep the largest cap seen across restarts.
(Lexicographic order is tried first; it is the FunSearch skeleton with a
constant priority.) Writes the best cap to candidate.json.
Usage: python3 baseline.py [seconds] [seed]
"""
import itertools
import json
import os
import random
import sys
import time

DIM = 8
PTS = list(itertools.product(range(3), repeat=DIM))
IDX = {p: i for i, p in enumerate(PTS)}


def greedy(order):
    blocked = bytearray(len(PTS))
    cap = []
    for i in order:
        if blocked[i]:
            continue
        y = PTS[i]
        for j in cap:
            x = PTS[j]
            blocked[IDX[tuple((-a - b) % 3 for a, b in zip(x, y))]] = 1
        blocked[i] = 1
        cap.append(i)
    return cap


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 50.0
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    t0 = time.time()
    best = greedy(range(len(PTS)))
    print("lexicographic greedy:", len(best))
    tries = 0
    while time.time() - t0 < budget:
        order = list(range(len(PTS)))
        rng.shuffle(order)
        cap = greedy(order)
        tries += 1
        if len(cap) > len(best):
            best = cap
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "candidate.json")
    with open(out, "w") as f:
        json.dump({"vectors": ["".join(map(str, PTS[i])) for i in best]}, f, indent=1)
    print("best size =", len(best), "after", tries, "random restarts")


if __name__ == "__main__":
    main()
