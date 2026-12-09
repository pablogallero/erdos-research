#!/usr/bin/env python3
"""Control for exact.c (session 179): primitive abundant exponent vectors with every a_i in 1..CAP_i, by brute force in Fractions.
Usage: brute_small.py DIGITS p1..p7 (only for tiny DIGITS, e.g. 3 or 4)."""
import sys, itertools
from fractions import Fraction as F
d=int(sys.argv[1]); ps=list(map(int,sys.argv[2:9]))
caps=[max(a for a in range(1,64) if p**a<=10**d) for p in ps]
def A(es): 
    r=F(1)
    for p,e in zip(ps,es):
        if e: r*=F(p**(e+1)-1,(p-1)*p**e)
    return r
out=[]
for es in itertools.product(*[range(1,c+1) for c in caps]):
    if A(es)>2 and all(A(es[:i]+(es[i]-1,)+es[i+1:])<=2 for i in range(7)): out.append(' '.join(map(str,es)))
for l in sorted(out): print(l)
