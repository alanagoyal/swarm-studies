#!/usr/bin/env python3
"""Checker for the van der Waerden number W(8, 3) (lower bound).

Candidate: {"colors": "0123..."}: a string of N digits from 0-7, where character i (1-based) is the
colour of the integer i. Valid when no three numbers a, a + d, a + 2d (d >= 1, all in 1..N) share a
colour (no monochromatic 3-term arithmetic progression). A valid colouring of 1..N shows W(8, 3) > N.
Score (larger is better) = N.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid", "score", "reason"}; exits 0 if valid, 1 otherwise. Python 3 standard library only.
"""
import json
import os
import sys

R = 8
MAX_N = 5000
MAX_BYTES = 1_000_000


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
    c = load(sys.argv[1])
    if not isinstance(c, dict) or not isinstance(c.get("colors"), str):
        result(False, None, 'expected {"colors": "0123..."}')
    s = c["colors"]
    n = len(s)
    if not 1 <= n <= MAX_N:
        result(False, None, "length must be between 1 and %d" % MAX_N)
    bad = next((i for i, ch in enumerate(s) if ch not in "01234567"), None)
    if bad is not None:
        result(False, None, "character %d is %s, not a digit 0-7" % (bad + 1, json.dumps(s[bad])))
    for a in range(n):
        for d in range(1, (n - 1 - a) // 2 + 1):
            if s[a] == s[a + d] == s[a + 2 * d]:
                result(False, None, "%d, %d, %d all have colour %s" % (a + 1, a + d + 1, a + 2 * d + 1, s[a]))
    result(True, n, "valid 8-colouring of 1..%d with no monochromatic 3-term progression" % n)


if __name__ == "__main__":
    main()
