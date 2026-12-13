#!/usr/bin/env python3
"""Checker for packing 26 circles in the unit square to maximise the sum of their radii.

Candidate: exactly 26 circles (x, y, r) with r > 0 that lie in the unit square [0,1] x [0,1]
and have disjoint interiors (touching is allowed). Checked exactly with rational arithmetic:
    r <= x <= 1 - r,   r <= y <= 1 - r,
    (x_i - x_j)^2 + (y_i - y_j)^2 >= (r_i + r_j)^2   for every pair i < j.
Score (larger is better): sum of the radii, exact.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid", "score", "reason", ...}; exit 0 if valid, 1 if invalid.
Python 3 standard library only.
"""
import decimal
import json
import os
import re
import sys
from fractions import Fraction

N_CIRCLES = 26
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
        if not isinstance(data, dict) or not isinstance(data.get("circles"), list):
            raise Invalid('expected an object with a "circles" list')
        cs = data["circles"]
        if len(cs) != N_CIRCLES:
            raise Invalid(f"expected exactly {N_CIRCLES} circles, got {len(cs)}")
        circles = []
        for i, c in enumerate(cs):
            if not isinstance(c, list) or len(c) != 3:
                raise Invalid(f"circles[{i}] must be [x, y, r]")
            x, y, r = (num(v, f"circles[{i}][{k}]") for k, v in enumerate(c))
            if r <= 0:
                raise Invalid(f"circle {i} has radius <= 0")
            if x - r < 0 or x + r > 1 or y - r < 0 or y + r > 1:
                raise Invalid(f"circle {i} is not inside the unit square")
            circles.append((x, y, r))
        for i in range(N_CIRCLES):
            xi, yi, ri = circles[i]
            for j in range(i + 1, N_CIRCLES):
                xj, yj, rj = circles[j]
                gap = (xi - xj) ** 2 + (yi - yj) ** 2 - (ri + rj) ** 2
                if gap < 0:
                    raise Invalid(f"circles {i} and {j} overlap (squared-distance shortfall {float(-gap):.3e})")
        score = sum(c[2] for c in circles)
        with decimal.localcontext() as ctx:
            ctx.prec = 40
            ctx.rounding = decimal.ROUND_FLOOR
            dec = str(decimal.Decimal(score.numerator) / decimal.Decimal(score.denominator))
        out(True, float(score), f"valid packing of {N_CIRCLES} circles", score_decimal_floor=dec)
    except Invalid as e:
        out(False, None, str(e))


if __name__ == "__main__":
    main()
