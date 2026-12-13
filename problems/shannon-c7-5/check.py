#!/usr/bin/env python3
"""Checker for an independent set in the 5th strong power of the 7-cycle C7.

Candidate: {"words": ["02020", "02112", ...]}: strings of 5 digits from 0-6, no duplicates.
Two different words clash when, in every position, their digits are equal or differ by 1 modulo 7
(so 0 and 6 are neighbours). Valid when no two words clash.
Score (larger is better) = number of words. Each valid set of size m shows the Shannon capacity
of C7 is at least m^(1/5).

Usage: python3 check.py candidate.json
Prints one JSON line {"valid", "score", "reason"}; exits 0 if valid, 1 otherwise. Python 3 standard library only.
"""
import itertools
import json
import os
import sys

Q, K = 7, 5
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
    if not isinstance(c, dict) or not isinstance(c.get("words"), list):
        result(False, None, 'expected {"words": ["01234", ...]}')
    words = c["words"]
    if len(words) > Q ** K:
        result(False, None, "too many words")
    chosen = {}
    for i, w in enumerate(words):
        if not isinstance(w, str) or len(w) != K or any(ch not in "0123456" for ch in w):
            result(False, None, "word %d is not a string of %d digits 0-6: %s" % (i, K, json.dumps(w)[:40]))
        t = tuple(int(ch) for ch in w)
        if t in chosen:
            result(False, None, "duplicate word %s" % w)
        chosen[t] = i
    offsets = [o for o in itertools.product((-1, 0, 1), repeat=K) if any(o)]
    for t, i in chosen.items():
        for o in offsets:
            u = tuple((a + b) % Q for a, b in zip(t, o))
            if u in chosen:
                result(False, None, "words %s and %s clash (every digit equal or adjacent mod 7)" % (words[i], words[chosen[u]]))
    result(True, len(chosen), "valid independent set of %d words in the 5th strong power of C7" % len(chosen))


if __name__ == "__main__":
    main()
