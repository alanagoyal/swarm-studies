#!/usr/bin/env python3
"""Convert FunSearch's n8_size512.txt (one [a, b, ...] list per line) to our format.

Usage: python3 convert.py n8_size512.txt > candidate.json
"""
import json
import sys

vecs = []
for line in open(sys.argv[1]):
    line = line.strip()
    if line:
        digits = [int(x) for x in line.strip("[]").split(",")]
        assert len(digits) == 8 and all(d in (0, 1, 2) for d in digits)
        vecs.append("".join(map(str, digits)))
print(json.dumps({"vectors": vecs}, indent=1))
