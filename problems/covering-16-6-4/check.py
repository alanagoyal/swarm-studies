#!/usr/bin/env python3
"""Checker for the covering design problem C(V, K, T) (see README.md).

Usage: python3 check.py <candidate.json>

Candidate format: {"v": V, "k": K, "t": T, "blocks": [[...], ...]}
  - every block is a list of K distinct integers from 1..V
  - no two blocks may be the same set
  - every T-element subset of {1..V} must lie inside at least one block
Score = number of blocks (smaller is better).

Prints one JSON line {"valid": bool, "score": int|null, "reason": str};
exits 0 if valid, 1 if invalid. Python 3 standard library only.
"""
import json
import sys
from itertools import combinations
from math import comb

V, K, T = 16, 6, 4
MAX_FILE_BYTES = 5_000_000      # a record-sized candidate is a few KB
MAX_BLOCKS = comb(V, T)         # never need more blocks than T-subsets


def result(valid, score, reason):
    print(json.dumps({"valid": valid, "score": score, "reason": reason}))
    sys.exit(0 if valid else 1)


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def reject_constant(name):
    raise ValueError(f"non-finite number {name} not allowed")


def main():
    if len(sys.argv) != 2:
        result(False, None, "usage: python3 check.py <candidate.json>")
    try:
        with open(sys.argv[1], "rb") as f:
            raw = f.read(MAX_FILE_BYTES + 1)
    except OSError as e:
        result(False, None, f"cannot read file: {e.__class__.__name__}")
    if len(raw) > MAX_FILE_BYTES:
        result(False, None, f"file larger than {MAX_FILE_BYTES} bytes")
    try:
        data = json.loads(raw.decode("utf-8"), parse_constant=reject_constant)
    except (ValueError, UnicodeDecodeError, RecursionError) as e:
        result(False, None, f"invalid JSON: {str(e)[:200]}")

    if not isinstance(data, dict):
        result(False, None, "top level must be a JSON object")
    expected_keys = {"v", "k", "t", "blocks"}
    if set(data.keys()) != expected_keys:
        result(False, None, f"object must have exactly the keys {sorted(expected_keys)}")
    for name, want in (("v", V), ("k", K), ("t", T)):
        if not is_int(data[name]) or data[name] != want:
            result(False, None, f"{name} must be the integer {want}")

    blocks = data["blocks"]
    if not isinstance(blocks, list):
        result(False, None, "blocks must be a list")
    if len(blocks) == 0:
        result(False, None, "blocks is empty")
    if len(blocks) > MAX_BLOCKS:
        result(False, None, f"too many blocks ({len(blocks)} > {MAX_BLOCKS})")

    seen = set()
    masks = []
    for i, block in enumerate(blocks):
        if not isinstance(block, list):
            result(False, None, f"block {i} is not a list")
        if len(block) != K:
            result(False, None, f"block {i} has {len(block)} entries, expected {K}")
        mask = 0
        for x in block:
            if not is_int(x):
                result(False, None, f"block {i} contains a non-integer entry")
            if not 1 <= x <= V:
                result(False, None, f"block {i} contains {x}, outside 1..{V}")
            bit = 1 << (x - 1)
            if mask & bit:
                result(False, None, f"block {i} repeats the point {x}")
            mask |= bit
        if mask in seen:
            result(False, None, f"block {i} is a duplicate of an earlier block")
        seen.add(mask)
        masks.append(mask)

    # Collect every T-subset covered by some block (as a bitmask of points).
    covered = set()
    for mask in masks:
        pts = [p for p in range(V) if mask >> p & 1]
        for sub in combinations(pts, T):
            m = 0
            for p in sub:
                m |= 1 << p
            covered.add(m)

    total = comb(V, T)
    if len(covered) != total:
        for sub in combinations(range(V), T):
            m = 0
            for p in sub:
                m |= 1 << p
            if m not in covered:
                example = [p + 1 for p in sub]
                break
        result(False, None,
               f"{total - len(covered)} of {total} {T}-subsets are not covered, e.g. {example}")

    result(True, len(blocks),
           f"valid ({V},{K},{T}) covering design with {len(blocks)} blocks")


if __name__ == "__main__":
    main()
