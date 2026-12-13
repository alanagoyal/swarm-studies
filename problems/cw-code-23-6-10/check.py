#!/usr/bin/env python3
"""Checker for the constant-weight code A(23, 6, 10).

Candidate: {"words": ["01101...", ...]}: binary strings of length 23, each with exactly ten 1s,
no duplicates, and every two words differing in at least 6 positions. (For words of equal weight 10
that means they share at most 7 positions holding a 1.)
Score (larger is better) = number of words.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid", "score", "reason"}; exits 0 if valid, 1 otherwise. Python 3 standard library only.
"""
import json
import os
import sys

N, D, W = 23, 6, 10
MAX_WORDS = 8000       # the best upper bound is 7521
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
    c = load(sys.argv[1])
    if not isinstance(c, dict) or not isinstance(c.get("words"), list):
        result(False, None, 'expected {"words": ["0110...", ...]}')
    words = c["words"]
    if len(words) > MAX_WORDS:
        result(False, None, "too many words (%d > %d)" % (len(words), MAX_WORDS))
    ints, seen = [], set()
    for i, w in enumerate(words):
        if not isinstance(w, str) or len(w) != N or any(ch not in "01" for ch in w):
            result(False, None, "word %d is not a string of %d characters 0/1: %s" % (i, N, json.dumps(w)[:40]))
        if w.count("1") != W:
            result(False, None, "word %d has %d ones, not %d" % (i, w.count("1"), W))
        if w in seen:
            result(False, None, "duplicate word %s" % w)
        seen.add(w)
        ints.append(int(w, 2))
    max_shared = W - D // 2      # distance = 2 * (W - shared)
    for i in range(len(ints)):
        a = ints[i]
        for j in range(i + 1, len(ints)):
            if (a & ints[j]).bit_count() > max_shared:
                dist = 2 * (W - (a & ints[j]).bit_count())
                result(False, None, "words %d and %d differ in only %d positions (need %d)" % (i, j, dist, D))
    result(True, len(ints), "valid (23, 6, 10) constant-weight code with %d words" % len(ints))


if __name__ == "__main__":
    main()
