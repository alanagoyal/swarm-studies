#!/usr/bin/env python3
"""Checker for the cap set problem in dimension 9 (F_3^9).

Candidate: a set of distinct vectors in {0,1,2}^9 containing no three distinct
x, y, z with x + y + z = 0 (mod 3) coordinate-wise (equivalently, no three
points on a line). Score: number of vectors (bigger is better).

Input JSON: {"vectors": ["012201101", "210001220", ...]}
  each vector is a string of exactly 9 characters from '0', '1', '2'.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid": bool, "score": int|null, "reason": str};
exits 0 if valid, 1 otherwise. Python 3 standard library only.
"""
import json
import os
import sys

DIM = 9
MAX_VECTORS = 3 ** DIM
MAX_BYTES = 2_000_000


def result(valid, score, reason):
    print(json.dumps({"valid": valid, "score": score, "reason": reason}))
    sys.exit(0 if valid else 1)


def _reject_constant(name):
    raise ValueError("non-finite number %s not allowed" % name)


def load(path):
    try:
        size = os.path.getsize(path)
    except OSError as e:
        result(False, None, "cannot read file: %s" % e)
    if size > MAX_BYTES:
        result(False, None, "file too large (%d bytes > %d)" % (size, MAX_BYTES))
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f, parse_constant=_reject_constant)
    except RecursionError:
        result(False, None, "JSON nested too deeply")
    except (ValueError, UnicodeDecodeError, OSError) as e:
        result(False, None, "invalid JSON: %s" % str(e)[:200])


def encode(s):
    """'0121...' -> (ones_mask, twos_mask); bit k refers to coordinate k."""
    a = b = 0
    for k, ch in enumerate(s):
        if ch == "1":
            a |= 1 << k
        elif ch == "2":
            b |= 1 << k
    return a, b


def main():
    if len(sys.argv) != 2:
        result(False, None, "usage: check.py candidate.json")
    data = load(sys.argv[1])
    if not isinstance(data, dict) or not isinstance(data.get("vectors"), list):
        result(False, None, "top level must be an object with a 'vectors' list")
    vecs = data["vectors"]
    if len(vecs) == 0:
        result(False, None, "no vectors")
    if len(vecs) > MAX_VECTORS:
        result(False, None, "more than 3^%d vectors" % DIM)
    seen = set()
    enc = []
    for i, s in enumerate(vecs):
        if not isinstance(s, str) or len(s) != DIM or s.strip("012") != "":
            result(False, None, "vector %d is not a string of %d digits from 0,1,2" % (i, DIM))
        if s in seen:
            result(False, None, "duplicate vector %s" % s)
        seen.add(s)
        enc.append(encode(s))

    # Insert vectors one by one. After inserting y, mark for every earlier x the
    # unique third point z = -(x + y) completing a line; a later vector landing
    # on a marked point closes a line. Any set larger than the true maximum
    # fails within its first (max + 1) vectors, so the work is bounded.
    blocked = {}  # key a | b << 9  ->  (index of x, index of y)
    for j, (ya, yb) in enumerate(enc):
        key = ya | (yb << DIM)
        if key in blocked:
            i, k = blocked[key]
            result(False, None, "three vectors on a line (sum to 0 mod 3): %s, %s, %s"
                   % (vecs[i], vecs[k], vecs[j]))
        for i in range(j):
            xa, xb = enc[i]
            # z = x + y over GF(3) in the (ones, twos) bit encoding
            t = (xa | yb) ^ (xb | ya)
            za = (xb | yb) ^ t
            zb = (xa | ya) ^ t
            # third point is -(x + y): swap ones and twos
            k2 = zb | (za << DIM)
            if k2 not in blocked:
                blocked[k2] = (i, j)
    result(True, len(enc), "cap set of %d vectors in F_3^%d" % (len(enc), DIM))


if __name__ == "__main__":
    main()
