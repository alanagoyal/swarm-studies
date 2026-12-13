#!/usr/bin/env python3
"""Naive baseline: a 5 x 5 grid of circles of radius 1/10, plus one small circle in the
gap between four of them (radius just under sqrt(2)/10 - 1/10). Standard library only.
Usage: python3 baseline.py [out.json]
"""
import json
import sys
from fractions import Fraction

circles = [[f"{(2 * i + 1) / 10:.1f}", f"{(2 * j + 1) / 10:.1f}", "0.1"] for i in range(5) for j in range(5)]
r = "0.0414213"  # sqrt(0.02) - 0.1 = 0.04142135..., rounded down
circles.append(["0.4", "0.4", r])
out = sys.argv[1] if len(sys.argv) > 1 else "candidate.json"
with open(out, "w") as f:
    json.dump({"circles": circles}, f, indent=1)
print("score", float(sum(Fraction(c[2]) for c in circles)))
