#!/usr/bin/env python3
"""Convert certificate.col (Chen, Zhu & Long; github.com/jeffchen006/Schur-Number-6)
to our format. File format: header "537 6", then 537 colour codes 0..5 for 1..537.

Usage: python3 convert.py certificate.col > candidate.json
"""
import json
import sys

tok = open(sys.argv[1]).read().split()
n, k = int(tok[0]), int(tok[1])
cols = [int(t) for t in tok[2:]]
assert len(cols) == n and all(0 <= c < k for c in cols)
parts = [[x for x in range(1, n + 1) if cols[x - 1] == c] for c in range(k)]
print(json.dumps({"parts": parts}))
