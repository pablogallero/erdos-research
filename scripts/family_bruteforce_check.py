#!/usr/bin/env python3
"""Session 156: independent check of the OUTPUTS of family() in scripts/odd_weird_family.py (draft §3).
For every exact prefix f of 1..4 odd primes with M <= MMAX, calls the script's own family(f, ...) with the real C
(the script's functions are loaded without running its search). Whenever it answers True, every non-deficient
n = M q^e <= NMAX (q prime > every prime of M, e >= 1) must be pseudoperfect: checked by a plain subset-sum
bitset over the proper divisors of n, independent of the script's P-description.
Run: python3 -I scripts/family_bruteforce_check.py   (expected last line: "... violations 0").
WARNING (session 257): this check cannot fail.  There is no odd weird number in its range, so it prints "violations 0" even if family()
always answers True (tried).  It is not evidence for family(); use scripts/owf_control/weird_control.py, which can fail."""
import itertools, os
from fractions import Fraction
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "odd_weird_family.py")).read()
src = src.split("k=int(sys.argv[1])")[0].replace("SIEVE_N=1<<24", "SIEVE_N=1<<22")
g = {"__name__": "owf_lib"}; exec(compile(src, "odd_weird_family.py", "exec"), g)
MMAX, NMAX = 200000, int(os.environ.get("NMAX", 3 * 10**6))
def divs(n):
    small = [d for d in range(1, int(n**0.5) + 1) if n % d == 0]
    return sorted(set(small + [n // d for d in small]))
def pseudo(n, ds):
    b = 1; mask = (1 << (n + 1)) - 1
    for d in ds[:-1]: b = (b | (b << d)) & mask
    return (b >> n) & 1 == 1
P = [p for p in range(3, 200) if g["isprime"](p)]
fam = true = checked = viol = 0
def rec(f, M, U, start):
    global fam, true, checked, viol
    if f:
        sigma = 1
        for p, e in f: sigma *= g["sig"](p, e)
        if sigma < 2 * M:  # deficient prefix: a family node
            fam += 1
            if g["family"](list(f), M, sigma, U.numerator, U.denominator, f[-1][0] + 2):
                true += 1
                for q in range(f[-1][0] + 2, NMAX // M + 1, 2):
                    if not g["isprime"](q): continue
                    n = M * q
                    while n <= NMAX:
                        ds = divs(n)
                        if sum(ds) >= 2 * n:
                            checked += 1
                            if not pseudo(n, ds): viol += 1; print("VIOLATION", f, q, n)
                        n *= q
    if len(f) == 4: return
    for i in range(start, len(P)):
        p = P[i]
        if M * p > MMAX: break
        e = 1; pe = p
        while M * pe <= MMAX:
            rec(f + [(p, e)], M * pe, U * Fraction(g["sig"](p, e), pe), i + 1)
            e += 1; pe *= p
rec([], 1, Fraction(1), 0)
print("families", fam, "True", true, "abundant n checked", checked, "violations", viol)
