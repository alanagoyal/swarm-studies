#!/usr/bin/env python3
"""Checker for the Schur number S(6) lower-bound problem.

Candidate: a split of {1, 2, ..., N} into at most 6 parts, each sum-free:
no part contains numbers a, b, c with a + b = c (a = b allowed, so a part
containing x cannot also contain 2x). Score: N (bigger is better).

Input JSON: {"parts": [[1, 4, 10, ...], [2, 3, ...], ...]}
  at most 6 lists of integers; together they must contain every integer
  1..N exactly once, for some N >= 1.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid": bool, "score": int|null, "reason": str};
exits 0 if valid, 1 otherwise. Python 3 standard library only.
"""
import json
import os
import sys

K = 6
MAX_N = 100_000      # performance guard (far above anything plausible)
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


def main():
    if len(sys.argv) != 2:
        result(False, None, "usage: check.py candidate.json")
    data = load(sys.argv[1])
    if not isinstance(data, dict) or not isinstance(data.get("parts"), list):
        result(False, None, "top level must be an object with a 'parts' list")
    parts = data["parts"]
    if not 1 <= len(parts) <= K:
        result(False, None, "need between 1 and %d parts, got %d" % (K, len(parts)))
    owner = {}
    masks = []
    for p, part in enumerate(parts):
        if not isinstance(part, list):
            result(False, None, "part %d is not a list" % p)
        m = 0
        for x in part:
            # bool is a subclass of int in Python; reject it explicitly
            if type(x) is not int:
                result(False, None, "part %d contains a non-integer: %r" % (p, x))
            if not 1 <= x <= MAX_N:
                result(False, None, "part %d contains %d, outside 1..%d" % (p, x, MAX_N))
            if x in owner:
                result(False, None, "%d appears more than once" % x)
            owner[x] = p
            m |= 1 << x
        masks.append(m)
    N = len(owner)
    if N == 0:
        result(False, None, "no numbers given")
    if max(owner) != N:
        missing = next(x for x in range(1, N + 1) if x not in owner)
        result(False, None, "numbers must be exactly 1..N; %d is missing" % missing)
    for p, part in enumerate(parts):
        m = masks[p]
        for a in part:
            # (m << a) & m has bit c set iff c - a and c are both in the part
            hit = (m << a) & m
            if hit:
                c = (hit & -hit).bit_length() - 1
                result(False, None, "part %d is not sum-free: %d + %d = %d" % (p, a, c - a, c))
    result(True, N, "{1..%d} split into %d sum-free parts" % (N, len(parts)))


if __name__ == "__main__":
    main()
