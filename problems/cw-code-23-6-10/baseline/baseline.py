#!/usr/bin/env python3
"""Naive baseline for A(23, 6, 10): random greedy, stdlib only, ~50 s.

Shuffle all weight-10 words of length 23 and add each one that is at distance >= 6 from every word
kept so far (it may share at most 7 ones with each). Restart with new shuffles until time runs out;
keep the largest code. Write candidate.json.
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
    words = [sum(1 << i for i in c) for c in itertools.combinations(range(23), 10)]
    best = []
    while time.time() < end:
        rng.shuffle(words)
        code = []
        for w in words:
            if time.time() > end and best:
                break
            if all((w & c).bit_count() <= 7 for c in code):
                code.append(w)
        if len(code) > len(best):
            best = code
    json.dump({"words": [format(w, "023b") for w in best]}, open("candidate.json", "w"))
    print(len(best))


if __name__ == "__main__":
    main()
