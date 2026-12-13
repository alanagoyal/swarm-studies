#!/usr/bin/env python3
"""Naive baseline for an independent set in the 5th strong power of C7: random greedy, stdlib only, ~50 s.

Shuffle all 7^5 words and add each one that clashes with no word kept so far (two words clash when
every digit is equal or adjacent mod 7). Repeat with new shuffles; keep the largest set. Write candidate.json.
Usage: python3 baseline.py [seconds] [seed]
"""
import itertools
import json
import random
import sys
import time


def main():
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 50
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    end = time.time() + secs
    allw = list(itertools.product(range(7), repeat=5))
    offs = list(itertools.product((-1, 0, 1), repeat=5))
    best = []
    while time.time() < end:
        rng.shuffle(allw)
        blocked, chosen = set(), []
        for w in allw:
            if w in blocked:
                continue
            chosen.append(w)
            for o in offs:
                blocked.add(tuple((a + b) % 7 for a, b in zip(w, o)))
        if len(chosen) > len(best):
            best = chosen
    json.dump({"words": ["".join(map(str, w)) for w in best]}, open("candidate.json", "w"))
    print(len(best))


if __name__ == "__main__":
    main()
