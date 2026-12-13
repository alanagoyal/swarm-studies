#!/usr/bin/env python3
"""Naive greedy baseline for the covering design C(V, K, T).

Repeatedly adds the K-subset of {1..V} that covers the most not-yet-covered
T-subsets (ties broken by lexicographic order), until everything is covered.
Deterministic, standard library only, runs in seconds.

Usage: python3 greedy.py [out.json]   (default: candidate.json next to this file)
"""
import heapq
import json
import os
import sys
from itertools import combinations

V, K, T = 15, 6, 4


def mask(points):
    m = 0
    for p in points:
        m |= 1 << p
    return m


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "candidate.json")
    uncovered = {mask(s) for s in combinations(range(V), T)}
    blocks = list(combinations(range(V), K))
    subs = [[mask(s) for s in combinations(b, T)] for b in blocks]
    # Lazy greedy: gains only go down, so stale heap entries are re-scored on pop.
    heap = [(-len(s), i) for i, s in enumerate(subs)]
    heapq.heapify(heap)
    chosen = []
    while uncovered:
        neg, i = heapq.heappop(heap)
        gain = sum(1 for m in subs[i] if m in uncovered)
        if heap and (-gain, i) > heap[0]:
            heapq.heappush(heap, (-gain, i))
            continue
        chosen.append([p + 1 for p in blocks[i]])
        uncovered.difference_update(subs[i])
    with open(out, "w") as f:
        json.dump({"v": V, "k": K, "t": T, "blocks": chosen}, f)
        f.write("\n")
    print(f"greedy: {len(chosen)} blocks -> {out}")


if __name__ == "__main__":
    main()
