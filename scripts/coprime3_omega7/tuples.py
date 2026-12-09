#!/usr/bin/env python3
"""List the 7-prime sets {p1<...<p7} of primes >= 5 with prod p/(p-1) > 2 (session 176).
Replacing a prime by a larger one lowers the product, so each loop stops at the first failing prime;
the script asserts that this happens before the prime list runs out. Expected: 5..19 with 23, 29, 31 or 37."""
from fractions import Fraction as F
P = [p for p in range(5, 2000) if all(p % d for d in range(2, int(p ** .5) + 1))]
res = []
def rec(start, chosen, ab):
    if len(chosen) == 7:
        if ab > 2: res.append(tuple(chosen))
        return
    for i in range(start, len(P)):
        a = ab * F(P[i], P[i] - 1); ub = a
        nxt = P[i + 1:i + 7 - len(chosen)]
        assert len(nxt) == 6 - len(chosen), "prime list too short"
        for q in nxt: ub *= F(q, q - 1)
        if ub <= 2: break
        rec(i + 1, chosen + [P[i]], a)
    else:
        raise AssertionError("loop did not stop: extend P")
rec(0, [], F(1))
print(res)
assert res == [(5, 7, 11, 13, 17, 19, q) for q in (23, 29, 31, 37)]
