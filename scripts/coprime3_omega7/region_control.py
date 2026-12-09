#!/usr/bin/env python3
"""Empirical control of the region-test soundness argument (session 179).
With tiny caps (DIGITS), enumerate by brute force (Fractions) every primitive abundant exponent vector with exponents up to
CAP_i + EXTRA, and check that each one with some coordinate above its cap has its (T, rest) pattern among the FLAG lines of exact.c.
Usage: region_control.py EXACT_OUTPUT DIGITS EXTRA p1..p7"""
import sys, itertools
from fractions import Fraction as F
out, d, extra = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); ps = list(map(int, sys.argv[4:11]))
caps = [max(a for a in range(1, 64) if p ** a <= 10 ** d) for p in ps]
flags = set(l.split(None, 1)[1].strip() for l in open(out) if l.startswith('FLAG'))
def A(es):
    r = F(1)
    for p, e in zip(ps, es):
        if e: r *= F(p ** (e + 1) - 1, (p - 1) * p ** e)
    return r
seen = missing = 0
for es in itertools.product(*[range(1, c + extra + 1) for c in caps]):
    T = sum(1 << i for i in range(7) if es[i] > caps[i])
    if not T: continue
    if A(es) > 2 and all(A(es[:i] + (es[i] - 1,) + es[i + 1:]) <= 2 for i in range(7)):
        seen += 1
        key = f"T={T} " + ' '.join('-1' if T >> i & 1 else str(es[i]) for i in range(7))
        if key not in flags: missing += 1; print("NOT FLAGGED", es)
print(f"caps {caps}: {seen} primitive vectors above the caps, {missing} not flagged")
sys.exit(1 if missing or not seen else 0)
