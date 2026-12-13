#!/usr/bin/env python3
"""Checker for the first autocorrelation inequality (upper bound on the constant C_1).

C_1 is the largest constant with  max_{-1/2<=t<=1/2} (f*f)(t) >= C_1 (integral of f)^2  for every
non-negative f supported on [-1/4, 1/4], where (f*f)(t) = integral f(t-x) f(x) dx.
Any non-negative f gives the upper bound C_1 <= max(f*f) / (integral f)^2.

Candidate: a non-negative step function on [-1/4, 1/4] with N equal steps of heights values[i]
(only ratios matter; any positive scale is fine). With step width w = 1/(2N) and heights a_i,
f*f is piecewise linear with knots at multiples of w, its value at the knots is w * (a*a)_k
(the discrete autoconvolution), so its maximum is attained at a knot, and exactly
    score = max(f*f) / (integral f)^2 = 2N * max_k (a*a)_k / (sum_i a_i)^2.
Smaller is better.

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

MAX_FILE_BYTES = 120_000_000
MAX_N = 2_500_000
MAX_DIGITS_PER_VALUE = 60       # digits in one decimal string
MAX_DECIMAL_PLACES = 40         # digits after the point (after applying any exponent)
MAX_PACKED_DIGITS = 160_000_000  # size limit for the exact big-number product

NUM_RE = re.compile(r"^\+?([0-9]+)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]{1,3}))?$")


class Invalid(Exception):
    pass


def out(valid, score=None, reason="", **extra):
    d = {"valid": valid, "score": score, "reason": reason}
    d.update(extra)
    print(json.dumps(d))
    sys.exit(0 if valid else 1)


def parse_values(raw):
    """Turn a list of ints / decimal strings into (ints, scale_exponent) with value_i = ints[i] / 10**p."""
    mant = []
    places = []
    for idx, x in enumerate(raw):
        if isinstance(x, bool):
            raise Invalid(f"values[{idx}] is a boolean")
        if isinstance(x, int):
            if x < 0:
                raise Invalid(f"values[{idx}] is negative")
            if x.bit_length() > 200:
                raise Invalid(f"values[{idx}] is too large")
            mant.append(x)
            places.append(0)
            continue
        if not isinstance(x, str):
            raise Invalid(f"values[{idx}] must be an integer or a decimal string (got {type(x).__name__})")
        if len(x) > MAX_DIGITS_PER_VALUE + 8:
            raise Invalid(f"values[{idx}] has too many characters")
        m = NUM_RE.match(x.strip())
        if not m:
            raise Invalid(f"values[{idx}] = {x[:40]!r} is not a non-negative decimal number")
        ip, fp, ex = m.group(1), m.group(2) or "", int(m.group(3) or 0)
        if len(ip) + len(fp) > MAX_DIGITS_PER_VALUE:
            raise Invalid(f"values[{idx}] has too many digits")
        p = len(fp) - ex
        digits = int(ip + fp)
        if p < 0:
            if -p > MAX_DIGITS_PER_VALUE:
                raise Invalid(f"values[{idx}] exponent too large")
            digits *= 10 ** (-p)
            p = 0
        if p > MAX_DECIMAL_PLACES:
            # allowed only if the trailing digits are zero
            extra = p - MAX_DECIMAL_PLACES
            if digits % (10 ** extra):
                raise Invalid(f"values[{idx}] has more than {MAX_DECIMAL_PLACES} decimal places")
            digits //= 10 ** extra
            p = MAX_DECIMAL_PLACES
        mant.append(digits)
        places.append(p)
    P = max(places) if places else 0
    if P:
        ints = [m * 10 ** (P - p) if p != P else m for m, p in zip(mant, places)]
    else:
        ints = mant
    return ints, P


def selfconv_max(a):
    """Exact max over k of (a*a)_k = sum_i a_i a_{k-i}, a non-negative ints.

    Kronecker substitution: pack a as a base-10^W number (W chosen so no coefficient can carry),
    square it exactly with the decimal module and read the base-10^W digits back. Zero-padded
    fixed-width chunks compare lexicographically like the integers they encode.
    Returns (max_value, k).
    """
    n = len(a)
    m = max(max(a), 1)
    bound = n * m * m
    W = len(str(bound)) + 1
    total = W * (2 * n - 1)
    if total > MAX_PACKED_DIGITS:
        raise Invalid("candidate too large to score (reduce the number of steps or digits)")
    fmt = "{:0%dd}" % W
    sa = "".join(fmt.format(x) for x in a)
    ctx = decimal.Context(prec=decimal.MAX_PREC, Emax=decimal.MAX_EMAX, Emin=decimal.MIN_EMIN,
                          traps=[decimal.Inexact, decimal.Rounded, decimal.InvalidOperation])
    A = decimal.Decimal(sa)
    prod = ctx.multiply(A, A)
    ps = format(prod, "f")
    if len(ps) > total:
        raise Invalid("internal error: carry overflow")
    ps = ps.zfill(total)
    best = None
    best_j = -1
    for j in range(0, total, W):
        c = ps[j:j + W]
        if best is None or c > best:
            best = c
            best_j = j // W
    # a_0 is the most significant chunk, so chunk j (from the left) is (a*a)_j
    return int(best), best_j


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
        out(False, None, f"file too large ({size} bytes > {MAX_FILE_BYTES})")
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f, parse_float=lambda s: s, parse_constant=_reject_constant)
    except Exception as e:
        out(False, None, f"invalid JSON: {str(e)[:200]}")
    try:
        if not isinstance(data, dict):
            raise Invalid("top level must be a JSON object")
        if "values" not in data:
            raise Invalid('missing key "values"')
        vals = data["values"]
        if not isinstance(vals, list):
            raise Invalid('"values" must be a list')
        N = len(vals)
        if N < 1:
            raise Invalid("need at least 1 step")
        if N > MAX_N:
            raise Invalid(f"too many steps ({N} > {MAX_N})")
        ints, P = parse_values(vals)  # heights are ints[i] / 10**P; the scale cancels
        S = sum(ints)
        if S == 0:
            raise Invalid("all heights are zero")
        cmax, k = selfconv_max(ints)
        # Independent recheck of the winning knot by direct summation.
        direct = 0
        for i in range(max(0, k - N + 1), min(N, k + 1)):
            direct += ints[i] * ints[k - i]
        if direct != cmax:
            raise Invalid("internal error: packed product disagrees with direct sum")
        score = Fraction(2 * N * cmax, S * S)
        with decimal.localcontext() as c:
            c.prec = 40
            c.rounding = decimal.ROUND_CEILING
            dec = str(decimal.Decimal(score.numerator) / decimal.Decimal(score.denominator))
        out(True, float(score), f"valid non-negative step function with {N} steps; max of f*f at knot {k}",
            score_exact=f"{score.numerator}/{score.denominator}", score_decimal_ceil=dec, steps=N)
    except Invalid as e:
        out(False, None, str(e))
    except (MemoryError, RecursionError):
        out(False, None, "candidate too large to score")


if __name__ == "__main__":
    main()
