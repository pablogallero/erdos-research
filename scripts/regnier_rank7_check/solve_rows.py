#!/usr/bin/env python3
"""Session 252: own exact solver for the equations of A. Regnier's claim (see accounting_check.py).  No code of that repository is used.

Problem: all odd N with sigma(N) = 2N + E, given base primes with minimum exponents and k further primes, increasing, above the last base prime,
the i-th of them >= floors[i].  Depth-first over boxes: every prime has an exact exponent or a minimum ("open").  A box is dropped only by:
  * its corner n (all minima) is non-deficient: then n itself is tested if it is complete, and every proper multiple has excess > E,
    because excess(pn) = p*excess(n) + sigma(n/p^v) (checked, not assumed: AssertionError otherwise);
  * index bound: U (open exponents saturated to p/(p-1)) times the smallest allowed further primes is <= 2 (for E < 0: < 2 - |E|/n);
  * local sums: F = product of the fixed sigma(p^e) divides sigma(N) and n divides N, so gcd(F, 2n) | E, and 4 | F needs E = 2 mod 4;
    for odd E, N is a square and (2 sqrt N)^2 = -2E modulo sigma(N), so -2E is a square modulo every small prime factor of F and has Jacobi symbol != -1.
A forbidden exact exponent only skips that exponent.  There is no cap on N, on a prime or on an exponent: a run that ends is a proof (by this program)
that the printed solutions are all.  Runs that hit the node/time budget are reported OPEN and prove nothing.

Usage: python3 -I solve_rows.py selftest
       python3 -I solve_rows.py run INVENTORY OUT KINDS NODE_CAP SECONDS   (rows done in OUT are skipped; KINDS e.g. def5,pos5,signed7,new7,fresh22)
"""
import ast
import sys
import time
from math import gcd

SMALL = [p for p in range(3, 2000) if all(p % d for d in range(2, int(p**0.5) + 1))]


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):       # never rejects a prime, so no branch is lost
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def jacobi(a, n):
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def sig(p, e):
    return (p**(e + 1) - 1) // (p - 1)


class Budget(Exception):
    pass


class Solver:
    def __init__(self, E, floors, node_cap=10**9, deadline=1e18):
        self.E, self.floors, self.cap, self.deadline = E, floors, node_cap, deadline
        self.step = 2 if E % 2 else 1
        self.nodes, self.sols, self.oksum = 0, [], {}

    def local_ok(self, p, e):
        """Test of one local sum on its own (odd E only)."""
        if self.E % 2 == 0:
            return True
        key = (p, e)
        if key not in self.oksum:
            s, a, ok = sig(p, e), -2 * self.E, True
            if jacobi(a, s) == -1:
                ok = False
            for l in SMALL:
                if not ok:
                    break
                if s % l == 0 and a % l and pow(a, (l - 1) // 2, l) != 1:
                    ok = False
            self.oksum[key] = ok
        return self.oksum[key]

    def fixed_ok(self, F, n):
        return self.E % gcd(F, 2 * n) == 0 and (F % 4 != 0 or self.E % 4 == 2)

    def run(self, base):
        """base: [(p, min exponent)], all open."""
        st = 2 if self.step == 2 else 1
        box = tuple((p, e + (e % 2 if st == 2 else 0), True) for p, e in base)
        stack = [(box, len(self.floors))]
        while stack:
            self.nodes += 1
            if self.nodes > self.cap or (self.nodes % 256 == 0 and time.time() > self.deadline):
                raise Budget
            self.node(*stack.pop(), stack)
        return self.sols

    def node(self, box, k, stack):
        E = self.E
        F = n = 1
        for p, e, o in box:
            n *= p**e
            if not o:
                F *= sig(p, e)
        if not self.fixed_ok(F, n):
            return
        # skip forbidden minima of the open exponents (at most 8 per visit: only a saving, never a cap)
        new = []
        for p, e, o in box:
            if o:
                for _ in range(8):
                    if self.local_ok(p, e) and self.fixed_ok(F * sig(p, e), n):
                        break
                    e += self.step
            new.append((p, e, o))
        box = tuple(new)
        n = s = un = ud = 1
        for p, e, o in box:
            q = p**e
            n, s = n * q, s * sig(p, e)
            un, ud = (un * p, ud * (p - 1)) if o else (un * sig(p, e), ud * q)
        d = 2 * n - s
        if d <= 0:
            if E < 0:
                return
            if k == 0 and -d == E and all(self.local_ok(p, e) for p, e, _ in box):
                self.sols.append(tuple((p, e) for p, e, _ in box))
            for p, e, o in box:                                     # every proper multiple in the box has excess > E
                assert not o or -d * p + s // sig(p, e) > E, (box, E)
            assert k == 0 or s > E, (box, E)
            return
        if k == 0 and E < 0 and -d == E:
            self.sols.append(tuple((p, e) for p, e, _ in box))      # larger completions are searched below
        open_ = [(p**(e + 1), i) for i, (p, e, o) in enumerate(box) if o]
        last = box[-1][0]
        # index bound with the smallest allowed further primes
        a, b, x = (un, ud, last) if E > 0 else (un * n - E * ud, ud * n, last)      # E < 0: U + |E|/n, weaker than needed
        for f in self.floors[len(self.floors) - k:]:
            x = max(f, x + 2)
            x |= 1
            while not all(x % l for l in SMALL if l * l <= x):       # x < 4*10^6 here is exact; larger x: a composite only weakens the bound
                x += 2
            a, b = a * x, b * (x - 1)
        if a < 2 * b or (a == 2 * b and E > 0):
            return
        if k == 0:
            if open_:
                self.split(box, k, min(open_)[1], stack)
            return
        gap = 2 * ud - un                                           # 2 - U = gap/ud
        lo = max(self.floors[len(self.floors) - k], last + 2)
        if k > 1 or E < 0:
            assert k == 1 or s > E, (box, E)                        # else n*q non-deficient could still be extended to excess E
            lo = max(lo, s // d + 1)                                # n*q deficient
        else:
            lo = max(lo, -((E - s) // d))                           # s(q+1) - 2nq <= E
        if gap <= 0:
            self.split(box, k, min(open_)[1], stack)
            return
        # U (q-1+k)/(q-1) >= 2 - |E|/(nq) for E < 0 and > 2 for E > 0 (telescoping over consecutive integers)
        hi = 1 + (k * un * n + max(0, -E) * ud) // (gap * n)
        if hi < lo:
            return
        if open_ and hi - lo > 40 * k:
            self.split(box, k, min(open_)[1], stack)
            return
        e0 = 2 if self.step == 2 else 1
        q = lo | 1
        while q <= hi:
            if is_prime(q):
                stack.append((box + ((q, e0, True),), k - 1))
            else:
                self.nodes += 0.05                                   # so that a wide scan also uses up the budget
            q += 2
            if hi - lo > 10**5 and (self.nodes > self.cap or time.time() > self.deadline):
                raise Budget

    def split(self, box, k, i, stack):
        p, e, _ = box[i]
        stack.append((box[:i] + ((p, e + self.step, True),) + box[i + 1:], k))
        if self.local_ok(p, e):
            stack.append((box[:i] + ((p, e, False),) + box[i + 1:], k))


def selftest():
    """Every odd N < 2*10^6 with 3 | N, 9..: compare with a sigma sieve for all excesses |E| <= 150, by support size (3, 4) and second prime 5 or 7."""
    L = 2 * 10**6
    sg = [0] * (L + 1)
    for i in range(1, L + 1, 2):
        for j in range(i, L + 1, 2 * i):
            sg[j] += i
    from collections import defaultdict
    want = defaultdict(set)
    for N in range(9, L, 2):
        E = sg[N] - 2 * N
        if E and abs(E) <= 150:
            f, m, p = [], N, 3
            while p * p <= m:
                if m % p == 0:
                    e = 0
                    while m % p == 0:
                        m, e = m // p, e + 1
                    f.append((p, e))
                p += 2
            if m > 1:
                f.append((m, 1))
            if f[0][0] == 3 and 3 <= len(f) <= 5 and f[1][0] in (5, 7):
                want[(E, len(f), f[1][0])].add(tuple(f))
    tests = found = skipped = extra = 0
    for E in [e for e in range(-150, 151) if e]:
        for w in (3, 4):
            for p2 in (5, 7):
                S = Solver(E, [0] * (w - 2), 5000)
                try:
                    got = set(S.run([(3, 1), (p2, 1)]))
                except (Budget, AssertionError):
                    skipped += 1
                    continue
                tests += 1
                miss = want[(E, w, p2)] - got
                assert not miss, (E, w, p2, miss)
                for g in got:                                       # each reported solution is a real one
                    n = s = 1
                    for p, e in g:
                        assert is_prime(p)
                        n, s = n * p**e, s * sig(p, e)
                    assert s == 2 * n + E
                found += len(want[(E, w, p2)])
                extra += len(got) - len(want[(E, w, p2)])
    print(f'selftest: {tests} complete runs, {skipped} not finished or outside the assertion; {found} solutions of the sieve below {L} all found, {extra} larger ones; 0 errors')


def selftest_odd():
    """The rules for odd E are not exercised by the sieve above (few squares), so test them on real squares N = x^2, x odd < 3000:
    every local sum of N must pass local_ok for E = sigma(N) - 2N, and the search for (E, support size, second prime) must find N."""
    good = runs = found = other = 0
    for x in range(3, 3000, 2):
        f, m, p = [], x, 3
        while p * p <= m:
            e = 0
            while m % p == 0:
                m, e = m // p, e + 2
            if e:
                f.append((p, e))
            p += 2
        if m > 1:
            f.append((m, 2))
        s = 1
        for p, e in f:
            s *= sig(p, e)
        E = s - 2 * x * x
        S = Solver(E, [0] * (len(f) - 2) if len(f) > 1 else [], 3000)
        for p, e in f:
            assert S.local_ok(p, e), (f, E)
            good += 1
        if len(f) in (3, 4) and f[0][0] == 3 and runs < 400:
            runs += 1
            try:
                got = S.run([(3, 2), (f[1][0], 2)])
                assert tuple(f) in got, (f, E, got)
                found += 1
            except (Budget, AssertionError) as err:
                if isinstance(err, AssertionError) and len(err.args[0]) == 3:
                    raise
                other += 1
    print(f'selftest_odd: {good} local sums of squares accepted; {found} of {runs} squares found by the search, {other} not finished or outside the assertion; 0 errors')


def main():
    if sys.argv[1] == 'selftest':
        selftest()
        return selftest_odd()
    inv, out, kinds, cap, secs = sys.argv[2], sys.argv[3], sys.argv[4].split(','), int(float(sys.argv[5])), float(sys.argv[6])
    end = time.time() + secs
    try:
        done = {int(l.split()[0]) for l in open(out) if ' DONE ' in l}
    except FileNotFoundError:
        done = set()
    for line in open(inv):
        if line.startswith('{') or time.time() > end:
            continue
        idx, kind, rank, p, r, E, rest = line.split(' ', 6)
        if kind not in kinds or int(idx) in done:
            continue
        cut = rest.index(']') + 1
        base, floors, E = ast.literal_eval(rest[:cut]), ast.literal_eval(rest[cut:].strip()), int(E)
        S, t0 = Solver(E, floors, cap, end), time.time()
        try:
            sols, state = S.run(base), 'DONE'
        except Budget:
            sols, state = S.sols, 'OPEN'
        with open(out, 'a') as fh:
            print(idx, kind, rank, p, r, E, state, 'nodes', int(S.nodes), 'sec', round(time.time() - t0, 1), 'solutions', sols, file=fh, flush=True)


main()
