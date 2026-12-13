#!/usr/bin/env python3
"""Convert one dimension-9 snake from the Caltech dataset CSV
(github.com/Math-AI-Caltech/Snake-in-the-Box, record_snakes.csv, columns
n,length,actions,vertices; dimension-9 rows extracted to
record_snakes_dim9_191.csv) into our vertex-list format.
Vertex integers have bit k = coordinate k; we write bit k as character DIM-1-k.

Usage: python3 convert.py record_snakes_dim9_191.csv [row_index] > candidate.json
"""
import csv
import json
import sys

DIM = 9
csv.field_size_limit(10 ** 8)
rows = list(csv.DictReader(open(sys.argv[1], newline="")))
row = rows[int(sys.argv[2]) if len(sys.argv) > 2 else 0]
assert int(row["n"]) == DIM
verts = [int(x) for x in row["vertices"].split()]
# cross-check vertices against the action (transition) sequence
v, walk = 0, [0]
for a in row["actions"].split():
    v ^= 1 << int(a)
    walk.append(v)
assert walk == verts and len(verts) - 1 == int(row["length"])
print(json.dumps({"path": [format(x, "0%db" % DIM) for x in verts]}, indent=1))
