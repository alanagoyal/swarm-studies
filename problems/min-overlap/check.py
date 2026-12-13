#!/usr/bin/env python3
"""Checker for the Erdos minimum overlap problem (upper bound on the constant M).

Candidate: a step function h on [0, 2] with N equal steps, h = values[i] / denominator
on step i. Constraints (exact): 0 <= h <= 1 everywhere and the integral of h is 1,
i.e. sum(values) == N * denominator / 2.

Score (smaller is better), computed exactly:
    score = sup over real shifts s of  integral h(x) * g(x + s) dx,   g = 1 - h on [0, 2],
where h and g are zero outside [0, 2]. The overlap is affine between shifts that are
whole multiples of the step width 2/N, so the supremum is attained at a grid shift:
    score = (2 / N) * max_k sum_i h_i * (1 - h_{i+k}).
This is an upper bound on the minimum overlap constant M (Haugland 2016 / Swinnerton-Dyer).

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
MAX_DENOMINATOR_DIGITS = 40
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


def correlate_max(a, b):
    """Exact max over k of c_k = sum_i a_i * b_{i+k} (all lags), a, b non-negative ints.

    Kronecker substitution: pack a and reversed b as base-10^W numbers (W chosen so that no
    coefficient can carry), multiply exactly with the decimal module, and read the digits back.
    Zero-padded fixed-width chunks compare lexicographically like the integers they encode.
    Returns (max_value, lag_index) with lag_index in the product's coefficient order.
    """
    n = len(a)
    bound = n * max(max(a), 1) * max(max(b), 1)
    W = len(str(bound)) + 1
    total = W * (2 * n - 1)
    if total > MAX_PACKED_DIGITS:
        raise Invalid("candidate too large to score (reduce the number of steps or digits)")
    fmt = "{:0%dd}" % W
    sa = "".join(fmt.format(x) for x in a)
    sb = "".join(fmt.format(x) for x in reversed(b))
    ctx = decimal.Context(prec=decimal.MAX_PREC, Emax=decimal.MAX_EMAX, Emin=decimal.MIN_EMIN,
                          traps=[decimal.Inexact, decimal.Rounded, decimal.InvalidOperation])
    prod = ctx.multiply(decimal.Decimal(sa), decimal.Decimal(sb))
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
        if N < 2:
            raise Invalid("need at least 2 steps")
        if N > MAX_N:
            raise Invalid(f"too many steps ({N} > {MAX_N})")
        # bare JSON floats were kept as their source text; treat them like decimal strings
        ints, P = parse_values(vals)
        den = data.get("denominator", 1)
        if isinstance(den, str):
            if not re.fullmatch(r"[0-9]{1,%d}" % MAX_DENOMINATOR_DIGITS, den):
                raise Invalid('"denominator" must be a positive integer')
            den = int(den)
        if isinstance(den, bool) or not isinstance(den, int) or den < 1 or len(str(den)) > MAX_DENOMINATOR_DIGITS:
            raise Invalid('"denominator" must be a positive integer (at most 40 digits)')
        D = den * 10 ** P  # h_i = ints[i] / D
        for i, a in enumerate(ints):
            if a > D:
                raise Invalid(f"step {i} has height {Fraction(a, D)} > 1")
        total = sum(ints)
        if 2 * total != N * D:
            diff = Fraction(2 * total - N * D, 2 * D)
            raise Invalid(f"integral of h must be exactly 1, i.e. sum of heights = N/2 = {Fraction(N, 2)}; "
                          f"sum - N/2 = {diff} (~{float(diff):.3e})")
        comp = [D - a for a in ints]
        cmax, j = correlate_max(ints, comp)
        # Independent recheck of the winning lag by direct summation.
        # Coefficient j of a(x) * reversed(b)(x) is sum_i a_i b_{N-1-j+i}.
        k = N - 1 - j
        direct = 0
        for i in range(N):
            t = i + k
            if 0 <= t < N:
                direct += ints[i] * comp[t]
        if direct != cmax:
            raise Invalid("internal error: packed product disagrees with direct sum")
        score = Fraction(2 * cmax, N * D * D)
        with decimal.localcontext() as c:
            c.prec = 40
            c.rounding = decimal.ROUND_CEILING
            dec = str(decimal.Decimal(score.numerator) / decimal.Decimal(score.denominator))
        out(True, float(score), f"valid step function with {N} steps; max overlap at shift {k} steps",
            score_exact=f"{score.numerator}/{score.denominator}", score_decimal_ceil=dec, steps=N)
    except Invalid as e:
        out(False, None, str(e))
    except (MemoryError, RecursionError):
        out(False, None, "candidate too large to score")


if __name__ == "__main__":
    main()
