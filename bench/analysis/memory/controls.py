#!/usr/bin/env python3
"""Positive/negative controls for the isomorphism searches used in compare_graphs.py and compare_kissing.py."""
import os, sys, random, json
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from compare_graphs import from_edge_txt, isomorphic
from compare_kissing import load, gram, cos_keys, Refiner, find_iso
random.seed(1)
g = from_edge_txt(os.path.join(HERE, "published/dd53/graph_5_3_n76.txt"))
p = list(g); random.shuffle(p)
h = nx.relabel_nodes(g, dict(zip(g, p)))
print("graph: published vs random relabelling (expect True):", isomorphic(g, h))
# degree-preserving double edge swap that keeps 5-regularity
k = g.copy(); nx.double_edge_swap(k, nswap=1, seed=3)
print("graph: published vs one double-edge swap (expect False):", isomorphic(g, k))
P, Q = load(os.path.join(HERE, "published/kissing11/solution_n604_d11.json"))
A, B = gram(P, Q); C, inv = cos_keys(A, B)
perm = np.random.default_rng(0).permutation(len(C))
C2 = C[np.ix_(perm, perm)]
n = len(C)
r = find_iso(Refiner([C, C2], len(inv)), np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64), C, C2, [200000])
print("kissing: published vs shuffled order (expect found):", r is not None)
