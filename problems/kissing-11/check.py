#!/usr/bin/env python3
"""Checker for the kissing number problem in dimension 11 (lower bound).

Candidate: a list of nonzero vectors in R^11. Each vector gives the direction of one outer unit
sphere (its centre is at 2x/|x|), so the configuration is valid exactly when every pair of
vectors makes an angle of at least 60 degrees:
    2 <x, y> <= |x| |y|     for all pairs,
checked exactly as: <x, y> <= 0, or 4 <x, y>^2 <= |x|^2 |y|^2.
Score (larger is better) = number of vectors.

Coordinates may be integers, decimal strings, or pairs [p, q] meaning p + q*sqrt(2) with p, q
integers or decimal strings (the current record lives in Z[sqrt 2]). All arithmetic is exact
in Z[sqrt 2]; the sign of a + b*sqrt(2) is decided by comparing a^2 with 2 b^2.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid", "score", "reason", ...}; exit 0 if valid, 1 if invalid.
Python 3 standard library only.
"""
import json
import os
import re
import sys

DIM = 11
MAX_VECTORS = 900          # the proven upper bound for d = 11 is 867
MAX_FILE_BYTES = 20_000_000
MAX_DIGITS = 40
NUM_RE = re.compile(r"^[+-]?([0-9]+)(?:\.([0-9]+))?$")


class Invalid(Exception):
    pass


def out(valid, score=None, reason="", **extra):
    d = {"valid": valid, "score": score, "reason": reason}
    d.update(extra)
    print(json.dumps(d))
    sys.exit(0 if valid else 1)


def parse_num(x, where):
    """Return (integer mantissa, decimal places)."""
    if isinstance(x, bool):
        raise Invalid(f"{where} is a boolean")
    if isinstance(x, int):
        if len(str(abs(x))) > MAX_DIGITS:
            raise Invalid(f"{where} has too many digits")
        return x, 0
    if not isinstance(x, str):
        raise Invalid(f"{where} must be an integer, a decimal string, or a [p, q] pair")
    s = x.strip()
    m = NUM_RE.match(s)
    if not m:
        raise Invalid(f"{where} = {s[:40]!r} is not a plain decimal number (no exponents)")
    ip, fp = m.group(1), m.group(2) or ""
    if len(ip) + len(fp) > MAX_DIGITS:
        raise Invalid(f"{where} has too many digits")
    v = int(ip + fp)
    if s.startswith("-"):
        v = -v
    return v, len(fp)


def sign(a, b):
    """Sign of a + b*sqrt(2) for integers a, b."""
    if a >= 0 and b >= 0:
        return 0 if a == 0 and b == 0 else 1
    if a <= 0 and b <= 0:
        return -1
    d = a * a - 2 * b * b  # never 0 for integers unless a = b = 0
    return 1 if (a > 0) == (d > 0) else -1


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
        if not isinstance(data, dict) or not isinstance(data.get("vectors"), list):
            raise Invalid('expected an object with a "vectors" list')
        vs = data["vectors"]
        n = len(vs)
        if n < 1:
            raise Invalid("no vectors")
        if n > MAX_VECTORS:
            raise Invalid(f"too many vectors ({n} > {MAX_VECTORS}); the kissing number in dimension 11 is at most 867")
        raw = []  # per vector: list of (p_mant, p_places, q_mant, q_places)
        P = 0
        for i, v in enumerate(vs):
            if not isinstance(v, list) or len(v) != DIM:
                raise Invalid(f"vectors[{i}] must have exactly {DIM} coordinates")
            row = []
            for k, c in enumerate(v):
                where = f"vectors[{i}][{k}]"
                if isinstance(c, list):
                    if len(c) != 2:
                        raise Invalid(f"{where} must be a number or a [p, q] pair")
                    pm, pp = parse_num(c[0], where + "[0]")
                    qm, qp = parse_num(c[1], where + "[1]")
                else:
                    pm, pp = parse_num(c, where)
                    qm, qp = 0, 0
                P = max(P, pp, qp)
                row.append((pm, pp, qm, qp))
            raw.append(row)
        # common scale 10**P (scaling all vectors by the same positive factor changes no angle)
        ps, qs = [], []
        for row in raw:
            ps.append([pm * 10 ** (P - pp) for pm, pp, _, _ in row])
            qs.append([qm * 10 ** (P - qp) for _, _, qm, qp in row])
        any_q = any(any(q) for q in qs)
        norms = []
        for i in range(n):
            p, q = ps[i], qs[i]
            a = sum(x * x for x in p) + 2 * sum(y * y for y in q)
            b = 2 * sum(x * y for x, y in zip(p, q))
            if a == 0 and b == 0:
                raise Invalid(f"vector {i} is zero")
            norms.append((a, b))
        for i in range(n):
            pi, qi = ps[i], qs[i]
            na, nb = norms[i]
            for j in range(i + 1, n):
                pj, qj = ps[j], qs[j]
                if any_q:
                    sa = sum(map(int.__mul__, pi, pj)) + 2 * sum(map(int.__mul__, qi, qj))
                    sb = sum(map(int.__mul__, pi, qj)) + sum(map(int.__mul__, qi, pj))
                else:
                    sa = sum(map(int.__mul__, pi, pj))
                    sb = 0
                if sign(sa, sb) <= 0:
                    continue
                ma, mb = norms[j]
                # |x|^2 |y|^2 - 4 <x,y>^2 in Z[sqrt 2]
                ra = na * ma + 2 * nb * mb - 4 * (sa * sa + 2 * sb * sb)
                rb = na * mb + nb * ma - 4 * (2 * sa * sb)
                if sign(ra, rb) < 0:
                    raise Invalid(f"vectors {i} and {j} are closer than 60 degrees")
        out(True, n, f"valid kissing configuration of {n} spheres in dimension {DIM}")
    except Invalid as e:
        out(False, None, str(e))


if __name__ == "__main__":
    main()
