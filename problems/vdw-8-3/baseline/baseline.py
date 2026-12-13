#!/usr/bin/env python3
"""Naive baseline for W(8, 3): random greedy colouring, stdlib only, ~50 s.

Colour 1, 2, 3, ... in order; integer x may take colour c unless some d has x - d and x - 2d both
coloured c. Pick a random allowed colour; stop at the first x with none. Keep the longest run over
restarts. Write candidate.json.
Usage: python3 baseline.py [seconds] [seed]
"""
import json
import random
import sys
import time


def run(rng):
    s = []
    while True:
        x = len(s)
        allowed = [c for c in range(8) if not any(s[x - d] == c == s[x - 2 * d] for d in range(1, x // 2 + 1))]
        if not allowed:
            return s
        s.append(rng.choice(allowed))


def main():
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 50
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    end, best = time.time() + secs, []
    while time.time() < end:
        s = run(rng)
        if len(s) > len(best):
            best = s
    json.dump({"colors": "".join(map(str, best))}, open("candidate.json", "w"))
    print(len(best))


if __name__ == "__main__":
    main()
