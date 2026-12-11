#!/usr/bin/env python3
"""Independent re-implementation of the cone procedure of the "43-smooth" preprint
(Nawaf, Zenodo 10.5281/zenodo.24589880, GitHub Epiqplayz/erdos-470-odd-weird-smoothness).

Written in session 192 from the description in the paper (Lemmas 2.1 and 2.2), NOT from their code.
The witness search is our own (as in scripts/ck_spotcheck/spotcheck.py). Exact arithmetic only (Fraction / int).

Claim checked: for every set S of odd primes <= P with |S| >= 3, every non-deficient n with support exactly S
has a pseudoperfect divisor (hence is pseudoperfect), so no odd weird number is P-smooth.
(|S| <= 2: I(n) < 3/2 * 5/4 < 2.)

Procedure on a cone C(e, F) = {f : f_p = e_p (p in F), f_p >= e_p (p in U = S \\ F)}:
  (i)   covered    if some known witness w divides prod p^e_p (then w divides every point of the cone);
  (ii)  witness    if I(e) >= 2: search a subset of proper divisors summing to sigma - 2n (re-checked);
                   if none exists, n is WEIRD (the claim fails);
  (iii) deficient  if I_max = prod_{F} I(p^e_p) * prod_{U} p/(p-1) <= 2 (strict bound when U nonempty);
  (iv)  |U| = 1    jump to the least a >= e_p with I(e[p:=a]) >= 2, then (i)/(ii) there; everything above is a
                   multiple, everything below is deficient;
  (v)   |U| >= 2   multi-jump (each p in U needs f_p >= a_p, a_p least with p^(a+1)(N-2D) > N, I_max = N/D),
                   then split on p = argmin (e_q, q) into C(e, F+p) and C(e+1_p, F).
Supports are processed by size, then lexicographically, and witnesses are shared across supports.

Usage: cone_check.py P [WITNESS_BUDGET] [NODE_BUDGET] [--list] [--with2]
Output: per-P summary line, and the list of witnesses if --list is given.
"""
import sys
from fractions import Fraction
from itertools import combinations

sys.setrecursionlimit(100000)


def odd_primes_upto(P):
    return [p for p in range(3, P + 1, 2) if all(p % d for d in range(3, int(p ** 0.5) + 1, 2))]


def sig_pp(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def I_pp(p, e):
    return Fraction(sig_pp(p, e), p ** e)


def value(S, e):
    n = 1
    for p in S:
        n *= p ** e[p]
    return n


def sigma(S, e):
    s = 1
    for p in S:
        s *= sig_pp(p, e[p])
    return s


def witness(S, e, budget):
    """Subset of proper divisors summing to sigma(n)-2n (sigma >= 2n assumed); None if none; 'UNKNOWN' on budget."""
    n = value(S, e)
    E = sigma(S, e) - 2 * n
    if E == 0:
        return []  # perfect: all proper divisors sum to n
    ds = [1]
    for p in S:  # only the divisors <= E are generated
        nxt = []
        for d in ds:
            for _ in range(e[p] + 1):
                if d > E:
                    break
                nxt.append(d)
                d *= p
        ds = nxt
    ds = sorted((d for d in ds if d < n), reverse=True)
    # fast path: plain greedy (largest divisor that fits); re-checked below like any witness
    x, out = E, []
    for d in ds:
        if d <= x:
            out.append(d)
            x -= d
            if x == 0:
                assert len(set(out)) == len(out) and sum(out) == E and all(n % d == 0 and d < n for d in out)
                return out
    suf = [0] * (len(ds) + 1)
    for i in range(len(ds) - 1, -1, -1):
        suf[i] = suf[i + 1] + ds[i]
    nodes = [0]
    out = []

    def go(i, x):
        if x == 0:
            return True
        nodes[0] += 1
        if nodes[0] > budget:
            raise TimeoutError
        while i < len(ds) and ds[i] > x:
            i += 1
        if i == len(ds) or suf[i] < x:
            return False
        out.append(ds[i])
        if go(i + 1, x - ds[i]):
            return True
        out.pop()
        return go(i + 1, x)

    try:
        ok = go(0, E)
    except (TimeoutError, RecursionError):
        return 'UNKNOWN'
    if not ok:
        return None
    assert len(set(out)) == len(out) and sum(out) == E and all(n % d == 0 and d < n for d in out)
    return out


class Run:
    def __init__(self, wbudget, nbudget):
        self.W = []          # witnesses as dicts {p: e}
        self.cur = []        # those with support inside the current support S
        self.wbudget = wbudget
        self.nbudget = nbudget
        self.stats = dict(nodes=0, covered=0, witness=0, deficient=0, jump1=0, multijump=0, split=0,
                          weird=0, unknown=0, maxexp=0)
        self.bad = []

    def covered(self, S, e):
        for w in self.cur:  # witnesses whose support is contained in S (same answer as scanning all of W)
            if all(q in e and e[q] >= a for q, a in w.items()):
                return True
        return False

    def leaf(self, S, e):
        """e is non-deficient; kill the cone above it."""
        if self.covered(S, e):
            self.stats['covered'] += 1
            return
        self.stats['maxexp'] = max(self.stats['maxexp'], max(e.values()))
        w = witness(S, e, self.wbudget)
        if w is None:
            self.stats['weird'] += 1
            self.bad.append(('WEIRD', dict(e)))
        elif w == 'UNKNOWN':
            self.stats['unknown'] += 1
            self.bad.append(('UNKNOWN', dict(e)))
        else:
            self.stats['witness'] += 1
            self.W.append(dict(e))
            self.cur.append(dict(e))

    def cone(self, S, e, F):
        self.stats['nodes'] += 1
        if self.stats['nodes'] > self.nbudget:
            raise RuntimeError('node budget')
        if self.covered(S, e):
            self.stats['covered'] += 1
            return
        I = Fraction(1)
        for p in S:
            I *= I_pp(p, e[p])
        if I >= 2:
            self.leaf(S, e)
            return
        U = [p for p in S if p not in F]
        Imax = Fraction(1)
        for p in S:
            Imax *= I_pp(p, e[p]) if p in F else Fraction(p, p - 1)
        if Imax <= 2:
            self.stats['deficient'] += 1
            return
        if len(U) == 1:
            p = U[0]
            e2 = dict(e)
            Ioth = I / I_pp(p, e[p])
            a = e[p]
            while Ioth * I_pp(p, a) < 2:
                a += 1
            e2[p] = a
            self.stats['jump1'] += 1
            self.leaf(S, e2)
            return
        N, D = Imax.numerator, Imax.denominator
        e2 = dict(e)
        for p in U:
            a = e[p]
            while p ** (a + 1) * (N - 2 * D) <= N:
                a += 1
            e2[p] = a
        if e2 != e:
            self.stats['multijump'] += 1
            self.cone(S, e2, F)  # re-examine the same cone, shrunk
            return
        p = min(U, key=lambda q: (e[q], q))
        self.stats['split'] += 1
        self.cone(S, e, F | {p})
        e3 = dict(e)
        e3[p] += 1
        self.cone(S, e3, F)


def main():
    P = int([a for a in sys.argv[1:] if not a.startswith('--')][0])
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    wbudget = int(args[1]) if len(args) > 1 else 10 ** 6
    nbudget = int(args[2]) if len(args) > 2 else 10 ** 7
    primes = odd_primes_upto(P)
    if '--with2' in sys.argv:  # negative control only: even numbers, must report weird ones (e.g. 70 = 2*5*7)
        primes = [2] + primes
    R = Run(wbudget, nbudget)
    nsupp = 0
    for k in range(3, len(primes) + 1):
        for S in combinations(primes, k):
            nsupp += 1
            R.cur = [w for w in R.W if set(w) <= set(S)]
            R.cone(list(S), {p: 1 for p in S}, frozenset())
        # partial progress (all supports of size <= k done), so that a timed-out run still says how far it got
        print(f"# done |S|<={k}: supports={nsupp} witnesses={len(R.W)} bad={len(R.bad)}", file=sys.stderr, flush=True)
    st = R.stats
    print(f"P={P} primes={len(primes)} supports={nsupp} " + ' '.join(f"{k}={v}" for k, v in st.items()))
    for b in R.bad:
        print('BAD', b)
    if '--list' in sys.argv:
        for w in R.W:
            print('W', ' '.join(f"{p}^{a}" for p, a in sorted(w.items())))
    sys.exit(1 if R.bad else 0)


if __name__ == '__main__':
    main()
