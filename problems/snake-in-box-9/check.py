#!/usr/bin/env python3
"""Checker for the snake-in-the-box problem in dimension 9.

Candidate: a path through corners of the 9-dimensional cube, written as a
list of 9-bit strings. Consecutive corners must differ in exactly one bit
(they are joined by a cube edge), no corner may repeat, and two corners that
are NOT consecutive on the path must differ in at least two bits (the path
never touches itself; i.e. it is an induced path). Score: number of edges,
which is len(path) - 1 (bigger is better).

Input JSON: {"path": ["000000000", "000000001", "000000011", ...]}

Usage: python3 check.py candidate.json
Prints one JSON line {"valid": bool, "score": int|null, "reason": str};
exits 0 if valid, 1 otherwise. Python 3 standard library only.
"""
import json
import os
import sys

DIM = 9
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
    data = load(sys.argv[1])
    if not isinstance(data, dict) or not isinstance(data.get("path"), list):
        result(False, None, "top level must be an object with a 'path' list")
    path = data["path"]
    if len(path) < 1:
        result(False, None, "empty path")
    if len(path) > 2 ** DIM:
        result(False, None, "path longer than the number of cube corners")
    verts = []
    pos = {}
    for i, s in enumerate(path):
        if not isinstance(s, str) or len(s) != DIM or s.strip("01") != "":
            result(False, None, "entry %d is not a string of %d bits" % (i, DIM))
        v = int(s, 2)
        if v in pos:
            result(False, None, "corner %s visited twice (positions %d and %d)" % (s, pos[v], i))
        pos[v] = i
        verts.append(v)
    for i in range(len(verts) - 1):
        d = verts[i] ^ verts[i + 1]
        if d == 0 or d & (d - 1):
            result(False, None, "steps %d->%d (%s -> %s) are not joined by a cube edge"
                   % (i, i + 1, path[i], path[i + 1]))
    for i, v in enumerate(verts):
        for k in range(DIM):
            j = pos.get(v ^ (1 << k))
            if j is not None and abs(i - j) != 1:
                result(False, None, "path touches itself: positions %d (%s) and %d (%s) "
                       "are adjacent corners but not consecutive" % (i, path[i], j, path[j]))
    result(True, len(verts) - 1, "induced path with %d edges in the %d-cube"
           % (len(verts) - 1, DIM))


if __name__ == "__main__":
    main()
