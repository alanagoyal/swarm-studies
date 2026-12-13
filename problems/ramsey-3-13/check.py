#!/usr/bin/env python3
"""Checker for the Ramsey R(3,13) lower-bound problem.

Candidate: a graph on n vertices with no clique of size 3 (triangle) and no independent
set of size 13. Score: n (bigger is better).

Input JSON: {"adjacency": ["0110...", "1010...", ...]}
  n strings of length n over '0'/'1'; row i, column j is '1' iff i~j.
  Must be symmetric with '0' on the diagonal.

Usage: python3 check.py candidate.json
Prints one JSON line {"valid": bool, "score": int|null, "reason": str};
exits 0 if valid, 1 otherwise. Python 3 standard library only.
"""
import json
import os
import sys

CLIQUE = 3        # forbidden clique size (s)
INDEP = 13        # forbidden independent-set size (t)
# R(3,13) <= 68 (Goedgebeur & Radziszowski 2013), so no valid graph has 68+ vertices.
MAX_N = 67
MAX_BYTES = 1_000_000


def result(valid, score, reason):
    print(json.dumps({"valid": valid, "score": score, "reason": reason}))
    sys.exit(0 if valid else 1)


def _reject_constant(name):
    raise ValueError("non-finite number %s not allowed" % name)


def load(path):
    try:
        size = os.path.getsize(path)
    except OSError as e:
        result(False, None, "cannot read file: %s" % e)
    if size > MAX_BYTES:
        result(False, None, "file too large (%d bytes > %d)" % (size, MAX_BYTES))
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f, parse_constant=_reject_constant)
    except RecursionError:
        result(False, None, "JSON nested too deeply")
    except (ValueError, UnicodeDecodeError, OSError) as e:
        result(False, None, "invalid JSON: %s" % str(e)[:200])


def parse_graph(data):
    if not isinstance(data, dict):
        return None, "top level must be a JSON object"
    rows = data.get("adjacency")
    if not isinstance(rows, list):
        return None, "missing 'adjacency' list of strings"
    n = len(rows)
    if n == 0:
        return None, "graph has no vertices"
    if n > MAX_N:
        return None, ("n=%d exceeds %d; R(%d,%d) upper bound proves no valid graph "
                      "that large exists" % (n, MAX_N, CLIQUE, INDEP))
    adj = [0] * n
    for i, r in enumerate(rows):
        if not isinstance(r, str):
            return None, "row %d is not a string" % i
        if len(r) != n:
            return None, "row %d has length %d, expected %d" % (i, len(r), n)
        if r.strip("01") != "":
            return None, "row %d contains characters other than '0'/'1'" % i
        if r[i] != "0":
            return None, "row %d has a loop (diagonal entry must be '0')" % i
        # bit j set iff r[j] == '1'
        adj[i] = int(r[::-1], 2)
    for i in range(n):
        for j in range(i + 1, n):
            if (adj[i] >> j & 1) != (adj[j] >> i & 1):
                return None, "matrix not symmetric at (%d,%d)" % (i, j)
    return adj, None


def find_clique(adj, n, k):
    """Return a list of k vertices forming a clique in adj, or None.

    Branch and bound on bitsets with a greedy-colouring bound.
    """
    if k <= 0:
        return []
    full = (1 << n) - 1
    stack = []

    def color_order(P):
        # Greedy colouring of P: returns list of (vertex, colour) in colour order.
        order = []
        c = 0
        U = P
        while U:
            c += 1
            Q = U
            while Q:
                low = Q & -Q
                v = low.bit_length() - 1
                Q &= ~low
                Q &= ~adj[v]
                U &= ~low
                order.append((v, c))
        return order

    def expand(P, need):
        # need >= 1 vertices still to pick from P
        if need == 1:
            if P:
                v = (P & -P).bit_length() - 1
                stack.append(v)
                return True
            return False
        if P.bit_count() < need:
            return False
        order = color_order(P)
        for idx in range(len(order) - 1, -1, -1):
            v, c = order[idx]
            if c < need:
                return False
            stack.append(v)
            if expand(P & adj[v], need - 1):
                return True
            stack.pop()
            P &= ~(1 << v)
        return False

    if expand(full, k):
        return list(stack)
    return None


def main():
    if len(sys.argv) != 2:
        result(False, None, "usage: check.py candidate.json")
    data = load(sys.argv[1])
    adj, err = parse_graph(data)
    if err:
        result(False, None, err)
    n = len(adj)
    full = (1 << n) - 1
    cl = find_clique(adj, n, CLIQUE)
    if cl is not None:
        result(False, None, "clique of size %d found: vertices %s" % (CLIQUE, sorted(cl)))
    comp = [(full & ~adj[i]) & ~(1 << i) for i in range(n)]
    ind = find_clique(comp, n, INDEP)
    if ind is not None:
        result(False, None, "independent set of size %d found: vertices %s" % (INDEP, sorted(ind)))
    result(True, n, "graph on %d vertices with no K%d and no independent set of size %d"
           % (n, CLIQUE, INDEP))


if __name__ == "__main__":
    main()
