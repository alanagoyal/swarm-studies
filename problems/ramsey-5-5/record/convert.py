#!/usr/bin/env python3
"""Convert one graph6 line (McKay's r55_42some.g6) to our candidate format.

Usage: python3 convert.py r55_42some.g6 [line_index] > candidate.json
"""
import json
import sys


def decode_graph6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    assert 0 <= n <= 62, "only short graph6 supported"
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    m = [[0] * n for _ in range(n)]
    p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                m[i][j] = m[j][i] = 1
            p += 1
    return m


if __name__ == "__main__":
    lines = [l for l in open(sys.argv[1]) if l.strip()]
    idx = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    m = decode_graph6(lines[idx])
    print(json.dumps({"adjacency": ["".join(map(str, r)) for r in m]}, indent=1))
