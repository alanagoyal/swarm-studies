#!/usr/bin/env python3
"""Convert a transition sequence (minortriad.com format: each hex digit is the
0-based dimension flipped at that step) into our vertex-list format, starting
at corner 00000000. Bit k of a vertex is character DIM-1-k of its string.

Usage: python3 convert.py sn8_transitions.txt > candidate.json
"""
import json
import sys

DIM = 8
ts = "".join(l for l in open(sys.argv[1]) if not l.startswith("#")).split()
ts = "".join(ts)
v = 0
verts = [v]
for ch in ts:
    d = int(ch, 16)
    assert d < DIM
    v ^= 1 << d
    verts.append(v)
print(json.dumps({"path": [format(x, "0%db" % DIM) for x in verts]}, indent=1))
