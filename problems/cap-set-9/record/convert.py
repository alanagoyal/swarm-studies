#!/usr/bin/env python3
"""Convert Holden's data/cap1104.csv (github.com/holdenmatt/capset-constructions,
commit b641ba35b2; header t,z1,z2,z3,z4,v1,v2,v3,v4; entries 0/1/2 with 2 = -1)
into our format: each row's 9 entries joined into one string, in header order.

Usage: python3 convert.py cap1104.csv > candidate.json
"""
import csv
import json
import sys

rows = list(csv.reader(open(sys.argv[1], newline="")))
header, body = rows[0], rows[1:]
assert header == ["t", "z1", "z2", "z3", "z4", "v1", "v2", "v3", "v4"]
vecs = []
for r in body:
    assert len(r) == 9 and all(x in ("0", "1", "2") for x in r)
    vecs.append("".join(r))
print(json.dumps({"vectors": vecs}, indent=1))
