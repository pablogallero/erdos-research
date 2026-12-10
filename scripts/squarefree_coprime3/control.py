#!/usr/bin/env python3
"""Control for check.py: plain enumeration over prime combinations (no DFS pruning).
The 9th prime of a primitive abundant 10-set is < 61 (5·…·29·61·67 already has abundancy < 2), so the first 9 primes are
chosen from [5, 59] and the 10th from [5, 1000]; for ω = 9 all primes from [5, 1000] with the first 8 from [5, 59]."""
from fractions import Fraction as F
from itertools import combinations
import importlib.util, os, sys
spec = importlib.util.spec_from_file_location("chk", os.path.join(os.path.dirname(os.path.abspath(__file__)), "check.py"))
chk = importlib.util.module_from_spec(spec); spec.loader.exec_module(chk)
small = [p for p in range(5, 60) if chk.isprime(p)]
big = [p for p in range(5, 1000) if chk.isprime(p)]
assert chk.abund([5, 7, 11, 13, 17, 19, 23, 29, 61, 67]) < 2
res = {}
for K in (9, 10):
    found = set()
    for pre in combinations(small, K - 1):
        for r in big:
            if r <= pre[-1]:
                continue
            ps = list(pre) + [r]
            if chk.primitive(ps):
                found.add(tuple(ps))
    dfs = {tuple(ps) for ps in chk.enumerate_sets(K) if chk.primitive(ps)}
    print(K, len(found), len(dfs), "EQUAL" if found == dfs else "DIFFERENT")
    assert max(ps[-1] for ps in found) < 1000 // 2
