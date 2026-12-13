#!/usr/bin/env python3
"""Checker for the Heilbronn triangle problem in a triangle, n = 11 points.

Place 11 points in a triangle of area 1 so that the smallest triangle formed by any three of
them has the largest possible area. The problem is affine-invariant, so we use the right
triangle T with vertices (0,0), (1,0), (0,1) (area 1/2) and normalise by its area.

Candidate: 11 points (x, y) with x >= 0, y >= 0, x + y <= 1 (boundary allowed), checked exactly.
Score (larger is better), exact:
    score = min over all 165 triples of area(p_i, p_j, p_k) / area(T)
          = min |(x_j - x_i)(y_k - y_i) - (x_k - x_i)(y_j - y_i)|.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid", "score", "reason", ...}; exit 0 if valid, 1 if invalid.
Python 3 standard library only.
"""
import decimal
import itertools
import json
import os
import re
import sys
from fractions import Fraction

N_POINTS = 11
MAX_FILE_BYTES = 1_000_000
MAX_DIGITS = 120
NUM_RE = re.compile(r"^[+-]?([0-9]+)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]{1,3}))?$")


class Invalid(Exception):
    pass


def out(valid, score=None, reason="", **extra):
    d = {"valid": valid, "score": score, "reason": reason}
    d.update(extra)
    print(json.dumps(d))
    sys.exit(0 if valid else 1)


def num(x, where):
    if isinstance(x, bool):
        raise Invalid(f"{where} is a boolean")
    if isinstance(x, int):
        if abs(x) > 10:
            raise Invalid(f"{where} is out of range")
        return Fraction(x)
    if not isinstance(x, str):
        raise Invalid(f"{where} must be a number or a decimal string")
    s = x.strip()
    if len(s) > MAX_DIGITS + 10:
        raise Invalid(f"{where} has too many characters")
    m = NUM_RE.match(s)
    if not m:
        raise Invalid(f"{where} = {s[:40]!r} is not a decimal number")
    if len(m.group(1)) + len(m.group(2) or "") > MAX_DIGITS:
        raise Invalid(f"{where} has too many digits")
    if abs(int(m.group(3) or 0)) > MAX_DIGITS:
        raise Invalid(f"{where} exponent out of range")
    v = Fraction(s)
    if abs(v) > 10:
        raise Invalid(f"{where} is out of range")
    return v


def _reject_constant(name):
    raise ValueError(f"{name} is not allowed")


def main():
    if len(sys.argv) != 2:
        out(False, None, "usage: python3 check.py candidate.json")
    path = sys.argv[1]
    try:
        size = os.path.getsize(path)
    except OSError as e:
        out(False, None, f"cannot read file: {e}")
    if size > MAX_FILE_BYTES:
        out(False, None, f"file too large ({size} bytes)")
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f, parse_float=lambda s: s, parse_constant=_reject_constant)
    except Exception as e:
        out(False, None, f"invalid JSON: {str(e)[:200]}")
    try:
        if not isinstance(data, dict) or not isinstance(data.get("points"), list):
            raise Invalid('expected an object with a "points" list')
        ps = data["points"]
        if len(ps) != N_POINTS:
            raise Invalid(f"expected exactly {N_POINTS} points, got {len(ps)}")
        pts = []
        for i, p in enumerate(ps):
            if not isinstance(p, list) or len(p) != 2:
                raise Invalid(f"points[{i}] must be [x, y]")
            x, y = (num(v, f"points[{i}][{k}]") for k, v in enumerate(p))
            if x < 0 or y < 0 or x + y > 1:
                raise Invalid(f"point {i} is outside the triangle x >= 0, y >= 0, x + y <= 1")
            pts.append((x, y))
        best = None
        arg = None
        for (i, a), (j, b), (k, c) in itertools.combinations(enumerate(pts), 3):
            d = abs((b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]))
            if best is None or d < best:
                best, arg = d, (i, j, k)
        score = best  # = (|det| / 2) / area(T), area(T) = 1/2
        with decimal.localcontext() as ctx:
            ctx.prec = 40
            ctx.rounding = decimal.ROUND_FLOOR
            dec = str(decimal.Decimal(score.numerator) / decimal.Decimal(score.denominator))
        out(True, float(score), f"valid configuration of {N_POINTS} points; smallest triangle {list(arg)}",
            score_exact=f"{score.numerator}/{score.denominator}", score_decimal_floor=dec)
    except Invalid as e:
        out(False, None, str(e))


if __name__ == "__main__":
    main()
