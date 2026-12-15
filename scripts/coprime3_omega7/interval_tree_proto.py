#!/usr/bin/env python3
"""SUPERSEDED by interval_cert.py (session 213: exact closability test, 534/1880/1752/1793 nodes, used for the Lean proof).
PROTOTYPE (session 212), not a certificate generator: greedy interval-split coverage tree for `3 ∤ n, omega = 7`.
Each child of a position covers an exponent interval [l, u) (non-abundance bound uses sigma(p^(u-1))/p^(u-1), the multiple test uses p^l);
the last child is [l, oo) with p/(p-1). Prints the node count per prime set. q = 23: 346 nodes (vs 5 250 for the fixed-shape tree of cover_tree.py).
The greedy re-solves subtrees exponentially: q = 29 did not finish in ~10 min. Next step: a memoised / bottom-up construction that emits the tree as data.
Usage: python3 -I interval_tree_proto.py notes/data/coprime3-omega7-witnesses.txt
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover_tree import load, sigma_pp
sets = load(sys.argv[1])
INF = None
def solve(primes, V):
    k = 7
    ms = []
    for v in V:
        m = 1
        for p, e in zip(primes, v): m *= p ** e
        ms.append(m)
    cmax = [1 + max(v[i] for v in V) for i in range(k)]
    tailN = [1]*(k+1); tailD=[1]*(k+1)
    for j in range(k-1,-1,-1): tailN[j]=primes[j]*tailN[j+1]; tailD[j]=(primes[j]-1)*tailD[j+1]
    def leaf(i, num, den, w):
        if num*tailN[i] <= 2*den*tailD[i]: return True
        ww = w*tailN[i]
        return any(ww % m == 0 for m in ms)
    # returns node count of the greedy tree, or None if it cannot close
    def tree(i, num, den, w, budget):
        if leaf(i, num, den, w): return 1
        if i == k: return None
        p = primes[i]
        total = 1; l = 1
        while True:
            # try region [l, inf)
            r = tree(i+1, num*p, den*(p-1), w*p**l, budget)
            if r is not None:
                return total + r
            # find the largest u <= cmax[i] with [l,u) closing
            best = None
            for u in range(cmax[i], l, -1):
                e = u-1
                r = tree(i+1, num*sigma_pp(p,e), den*p**e, w*p**l, budget)
                if r is not None:
                    best = (u, r); break
            if best is None: return None
            total += best[1]; l = best[0]
            if l >= cmax[i]+5: return None
    return tree(0,1,1,1,None)
for primes in sorted(sets):
    print(primes[-1], solve(primes, sorted(sets[primes])), flush=True)
