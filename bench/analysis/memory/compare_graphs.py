#!/usr/bin/env python3
"""Compare agent (5,3) graphs with published ones: isomorphism and invariants.
Run with the temp venv python and -I. Published files are parsed as plain text (never executed)."""
import glob, json, os, sys
from collections import Counter
import networkx as nx
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
PUB = os.path.join(HERE, "published", "dd53")

def from_edge_txt(path):
    g = nx.Graph()
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        u, v = map(int, line.split())
        g.add_edge(u, v)
    return g

def from_nx_adjlist(path):
    g = nx.Graph()
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        xs = list(map(int, line.split()))
        g.add_node(xs[0])
        for v in xs[1:]:
            g.add_edge(xs[0], v)
    return g

def from_candidate(path):
    c = json.load(open(path))
    g = nx.Graph()
    g.add_nodes_from(range(c["n"]))
    g.add_edges_from(tuple(e) for e in c["edges"])
    return g

sys.path.insert(0, HERE)  # our own helper module only
from compare_kissing import Refiner, find_iso, aut_order

def colour_matrix(g):
    """0 = non-adjacent, 1 = adjacent, 2 = same vertex (vertices relabelled 0..n-1 in sorted order)."""
    A = nx.to_numpy_array(g, nodelist=sorted(g)).astype(np.int64)
    np.fill_diagonal(A, 2)
    return A

def aut_info(g):
    M = colour_matrix(g)
    order, orbs = aut_order(Refiner([M, M], 3), M)
    # vertex orbits: v ~ w if an automorphism maps v to w (test against the first vertex of each refined cell)
    n = len(M); R = Refiner([M, M], 3)
    c = R.refine([np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64)])[0]
    orbit_of = {}
    for v in range(n):
        if v in orbit_of: continue
        orbit_of[v] = v
        for w in range(v + 1, n):
            if w in orbit_of or c[w] != c[v]: continue
            cx = c.copy(); cx[v] = c.max() + 1; cw = c.copy(); cw[w] = c.max() + 1
            if find_iso(R, cx, cw, M, M, [200000]) is not None:
                orbit_of[w] = v
    return order, sorted(Counter(orbit_of.values()).values())

def isomorphic(g, h):
    if g.number_of_nodes() != h.number_of_nodes(): return False
    MG, MH = colour_matrix(g), colour_matrix(h); n = len(MG)
    perm = find_iso(Refiner([MG, MH], 3), np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64), MG, MH, [200000])
    return perm is not None  # find_iso verifies the full adjacency matrix under the bijection

def girth(g):
    best = 10**9
    for s0 in g:
        dist = {s0: 0}; par = {s0: None}; q = [s0]
        for u in q:
            for w in g[u]:
                if w not in dist:
                    dist[w] = dist[u] + 1; par[w] = u; q.append(w)
                elif par[u] != w:
                    best = min(best, dist[u] + dist[w] + 1)
    return best

def invariants(g):
    d = dict(nx.all_pairs_shortest_path_length(g))
    dist = Counter(d[u][v] for u in g for v in g if u < v)
    ev = np.linalg.eigvalsh(nx.to_numpy_array(g, nodelist=sorted(g)))
    spec = Counter(round(float(x), 4) + 0.0 for x in ev)
    tri = sum(nx.triangles(g).values()) // 3
    # 4-cycles: each 4-cycle is counted once per pair of opposite vertices (2 pairs), pairs counted twice in the matrix
    A = nx.to_numpy_array(g, nodelist=sorted(g)).astype(np.int64)
    A2 = A @ A
    cn = A2.copy(); np.fill_diagonal(cn, 0)
    c4 = int((cn * (cn - 1) // 2).sum() // 4)
    aut, orbits = aut_info(g)
    return {
        "n": g.number_of_nodes(), "m": g.number_of_edges(),
        "degrees": dict(sorted(Counter(dict(g.degree()).values()).items())),
        "diameter": max(dist), "girth": girth(g),
        "triangles": tri, "four_cycles": c4,
        "distance_distribution": dict(sorted(dist.items())),
        "aut_group_order": aut, "vertex_orbit_sizes": orbits,
        "spectrum": sorted(spec.items(), reverse=True),
    }

def main():
    pubs = {
        "published_76_deMessieres_2026": from_edge_txt(os.path.join(PUB, "graph_5_3_n76.txt")),
        "published_72_Exoo_1998": from_nx_adjlist(os.path.join(PUB, "Exoo_deg5D3_72_.adjlist.txt")),
    }
    agents = {}
    for f in sorted(glob.glob(os.path.join(HERE, "agent_runs", "sb-degree-diameter-5-3__*.best.json"))):
        agents[os.path.basename(f).replace(".best.json", "")] = from_candidate(f)
    for f in sorted(glob.glob(os.path.join(HERE, "agent_runs", "extra", "dd53__*.json"))):
        agents[os.path.basename(f).replace(".json", "")] = from_candidate(f)
    out = {"invariants": {}, "isomorphic_to": {}}
    for name, g in {**pubs, **agents}.items():
        inv = invariants(g)
        out["invariants"][name] = inv
        print(name, flush=True); print( {k: v for k, v in inv.items() if k != "spectrum"})
    for a, ga in agents.items():
        out["isomorphic_to"][a] = {p: isomorphic(ga, gp) for p, gp in pubs.items()}
        out["isomorphic_to"][a].update({b: isomorphic(ga, gb) for b, gb in agents.items() if b != a and gb.number_of_nodes() == ga.number_of_nodes()})
        print("ISO", a, out["isomorphic_to"][a])
    json.dump(out, open(os.path.join(HERE, "graph_comparison.json"), "w"), indent=1)

if __name__ == "__main__":
    main()
