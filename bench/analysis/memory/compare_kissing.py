#!/usr/bin/env python3
"""Compare kissing configurations in R^11 up to rotation/reflection.
Exact Gram matrices over Z[sqrt2]; invariants (inner-product distribution, contacts per vector, antipodality,
frame spectrum); joint colour refinement; and an individualisation-refinement search for a bijection that
preserves every pairwise cosine exactly. Two spanning configurations with equal Gram matrices (after
normalising) are congruent by an orthogonal map, so a found bijection proves they are the same configuration.
Usage: python -I compare_kissing.py name=path [name=path ...]   (published files are parsed, never executed)"""
import json, sys, os
from fractions import Fraction
from collections import Counter
import numpy as np

def parse_num(x):
    if isinstance(x, int): return Fraction(x)
    if isinstance(x, str): return Fraction(x)
    raise ValueError(x)

def load(path):
    d = json.load(open(path), parse_float=str)
    vs = d["vectors"]
    rows = []
    for v in vs:
        if len(v) == 22 and all(isinstance(t, int) for t in v):          # EinsteinArena [p0,q0,...] format
            rows.append([(Fraction(v[2*k]), Fraction(v[2*k+1])) for k in range(11)])
        else:
            assert len(v) == 11
            rows.append([(parse_num(c[0]), parse_num(c[1])) if isinstance(c, list) else (parse_num(c), Fraction(0)) for c in v])
    den = 1
    for r in rows:
        for p, q in r:
            den = np.lcm(den, np.lcm(p.denominator, q.denominator))
    P = np.array([[int(p * den) for p, q in r] for r in rows], dtype=object)
    Q = np.array([[int(q * den) for p, q in r] for r in rows], dtype=object)
    return P, Q

def gram(P, Q):
    A = (P.dot(P.T) + 2 * Q.dot(Q.T))
    B = (P.dot(Q.T) + Q.dot(P.T))
    return A, B

def cos_keys(A, B):
    n = A.shape[0]
    na, nb = A.diagonal(), B.diagonal()
    assert all(b == 0 for b in nb) and len(set(na)) == 1, "vectors must share one rational squared norm"
    N = na[0]
    keys = {}
    C = np.zeros((n, n), dtype=np.int64)
    vals = {}
    for i in range(n):
        for j in range(n):
            k = (Fraction(int(A[i, j]), int(N)), Fraction(int(B[i, j]), int(N)))
            C[i, j] = keys.setdefault(k, len(keys))
    inv = {v: k for k, v in keys.items()}
    return C, inv

def fmt(k):
    a, b = k
    s = str(a) if b == 0 else (f"{a}{'+' if b > 0 else '-'}{abs(b)}*sqrt2" if a != 0 else f"{b}*sqrt2")
    return s

class Refiner:
    """Joint colour refinement on several edge-coloured complete graphs with a shared colour vocabulary."""
    def __init__(self, mats, ncol):
        self.mats = mats; self.ncol = ncol
        self.onehots = [[(M == c) for c in range(ncol)] for M in mats]
    def refine(self, cols):
        # cols: list of int arrays (one per graph), shared namespace. Returns stable refinement.
        while True:
            k = max(int(c.max()) for c in cols) + 1
            sigs = []
            for g, c in enumerate(cols):
                H = np.zeros((len(c), k), dtype=np.int64); H[np.arange(len(c)), c] = 1
                parts = [c[:, None]] + [self.onehots[g][e].astype(np.int64) @ H for e in range(self.ncol)]
                sigs.append(np.hstack(parts))
            allrows = np.vstack(sigs)
            _, new = np.unique(allrows, axis=0, return_inverse=True)
            new = new.ravel()
            out, s = [], 0
            for c in cols:
                out.append(new[s:s + len(c)]); s += len(c)
            if len(np.unique(new)) == len(np.unique(np.concatenate(cols))):
                return out
            cols = out

def hist(c):
    return sorted(Counter(Counter(c.tolist()).values()).items())

def find_iso(R, cX, cY, MX, MY, budget=[200000]):
    """Individualisation-refinement search for a colour-preserving bijection X->Y. Returns perm or None."""
    cX, cY = R.refine([cX, cY])
    if Counter(cX.tolist()) != Counter(cY.tolist()):
        return None
    n = len(cX)
    cnt = Counter(cX.tolist())
    if all(v == 1 for v in cnt.values()):
        posY = {int(c): i for i, c in enumerate(cY)}
        perm = np.array([posY[int(c)] for c in cX])
        return perm if np.array_equal(MX, MY[np.ix_(perm, perm)]) else None
    # smallest non-singleton cell
    cell = min((v, c) for c, v in cnt.items() if v > 1)[1]
    x = int(np.where(cX == cell)[0][0])
    new = int(max(cX.max(), cY.max())) + 1
    for y in np.where(cY == cell)[0]:
        budget[0] -= 1
        if budget[0] < 0:
            raise RuntimeError("search budget exhausted")
        cx2 = cX.copy(); cx2[x] = new
        cy2 = cY.copy(); cy2[int(y)] = new
        r = find_iso(R, cx2, cy2, MX, MY, budget)
        if r is not None:
            return r
    return None

def aut_order(R, M, max_levels=40):
    """|Aut| via a stabiliser chain: at each level, the orbit of the individualised vertex is the set of
    vertices w in its cell such that some automorphism (fixing earlier base points) maps it to w."""
    n = M.shape[0]
    c = R.refine([np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64)])[0]
    order, base, orbits = 1, [], []
    for _ in range(max_levels):
        cnt = Counter(c.tolist())
        if all(v == 1 for v in cnt.values()):
            break
        cell = min((v, k) for k, v in cnt.items() if v > 1)[1]
        members = [int(i) for i in np.where(c == cell)[0]]
        x = members[0]
        new = int(c.max()) + 1
        cx = c.copy(); cx[x] = new
        orb = 1
        for w in members[1:]:
            cw = c.copy(); cw[w] = new
            if find_iso(R, cx.copy(), cw, M, M, [200000]) is not None:
                orb += 1
        order *= orb; base.append(x); orbits.append(orb)
        c = R.refine([cx, cx.copy()])[0]
    return order, orbits

def main():
    items = [a.split("=", 1) for a in sys.argv[1:]]
    confs = {}
    for name, path in items:
        P, Q = load(path)
        A, B = gram(P, Q)
        confs[name] = (A, B)
    # shared cosine vocabulary
    allkeys = {}
    mats, invs = {}, {}
    for name, (A, B) in confs.items():
        C, inv = cos_keys(A, B)
        remap = np.zeros(len(inv), dtype=np.int64)
        for local, k in inv.items():
            remap[local] = allkeys.setdefault(k, len(allkeys))
        mats[name] = remap[C]
    names = list(confs)
    keyname = {v: fmt(k) for k, v in allkeys.items()}
    report = {}
    R = Refiner([mats[n] for n in names], len(allkeys))
    for name in names:
        M = mats[name]; n = M.shape[0]
        A, B = confs[name]
        iu = np.triu_indices(n, 1)
        dist = Counter(keyname[int(v)] for v in M[iu])
        contact_key = [v for k, v in allkeys.items() if k == (Fraction(1, 2), 0)]
        ck = contact_key[0] if contact_key else -1
        per = Counter(int((M[i] == ck).sum()) for i in range(n))
        anti_key = [v for k, v in allkeys.items() if k == (Fraction(-1), 0)]
        antipodal = bool(anti_key) and all((M[i] == anti_key[0]).sum() == 1 for i in range(n))
        G = np.array((A + B * np.sqrt(2)), dtype=float) / float(A[0, 0])
        ev = np.linalg.eigvalsh(G)
        nz = sorted([round(float(e), 6) for e in ev if abs(e) > 1e-8], reverse=True)
        # per-vector profile classes
        prof = Counter(tuple(sorted(Counter(int(x) for x in M[i]).items())) for i in range(n))
        report[name] = {"n": n, "inner_product_distribution": dict(sorted(dist.items(), key=lambda t: -float(eval_key(t[0])))),
                        "contacts_total": dist.get("1/2", 0), "contacts_per_vector": dict(sorted(per.items())),
                        "antipodal": antipodal, "frame_spectrum_nonzero": nz, "profile_classes": len(prof)}
        print(name, json.dumps(report[name]), flush=True)
    # joint refinement histograms
    for name in names:
        M = mats[name]; Rn = Refiner([M, M], len(allkeys))
        c = Rn.refine([np.zeros(len(M), dtype=np.int64), np.zeros(len(M), dtype=np.int64)])[0]
        report[name]["refined_cell_sizes"] = hist(c)
        print(name, "refined cell sizes (size, how many cells):", report[name]["refined_cell_sizes"], flush=True)
    pairs = {}
    for i, a in enumerate(names):
        for b in names[i + 1:]:
            if mats[a].shape != mats[b].shape:
                continue
            Rab = Refiner([mats[a], mats[b]], len(allkeys))
            n = mats[a].shape[0]
            try:
                perm = find_iso(Rab, np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64), mats[a], mats[b], [200000])
                res = "same configuration (exact Gram-preserving bijection found)" if perm is not None else "different (no Gram-preserving bijection exists)"
            except RuntimeError as e:
                res = "unknown (" + str(e) + ")"
            pairs[f"{a} vs {b}"] = res
            print("ISO", a, "vs", b, ":", res, flush=True)
    report["pairs"] = pairs
    if os.environ.get("AUT"):
        for name in names:
            Rn = Refiner([mats[name], mats[name]], len(allkeys))
            try:
                o, orbs = aut_order(Rn, mats[name])
                report[name]["aut_order"] = o; report[name]["aut_stabiliser_orbits"] = orbs
                print(name, "aut order", o, orbs, flush=True)
            except RuntimeError as e:
                print(name, "aut failed", e, flush=True)
    out = os.environ.get("OUT")
    if out:
        json.dump(report, open(out, "w"), indent=1, default=str)

def eval_key(s):
    s = s.replace("*sqrt2", "*1.41421356237")
    try:
        return eval(s, {"__builtins__": {}})
    except Exception:
        return 0

if __name__ == "__main__":
    main()
