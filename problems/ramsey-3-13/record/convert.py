#!/usr/bin/env python3
"""Convert google-research's 'R(3, 13) >= 61.txt' (printed 0/1 matrix) to our format.

Usage: python3 convert.py "R(3, 13) >= 61.txt" > candidate.json
"""
import json
import sys

vals = open(sys.argv[1]).read().replace("[", " ").replace("]", " ").split()
n = int(round(len(vals) ** 0.5))
assert n * n == len(vals) and set(vals) <= {"0", "1"}
rows = ["".join(vals[i * n:(i + 1) * n]) for i in range(n)]
print(json.dumps({"adjacency": rows}, indent=1))
