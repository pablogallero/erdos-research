#!/usr/bin/env python3
"""Option H, step 1-2 (session 199): independent enumeration of ONE root, sharing no code with owf.

Lists every primitive non-deficient number n = b^E * p_2^a_2 * ... * p_K^a_K with b < p_2 < ... < p_K odd primes
(b = 3 by default; b = 2 only for the negative control), the exponent of b fixed to E, the other exponents >= 1 free,
and tests each one for pseudoperfectness with the witness search of scripts/smooth43_check/cone_check.py
(re-checked witnesses; 'UNKNOWN' is reported, never counted as pseudoperfect).

Method (Dickson's finiteness argument made into an algorithm; exact integer arithmetic everywhere):
  * A prime chosen during the prime DFS gets exponent "inf" (rho(p^inf) := p/(p-1), the supremum of rho(p^a)).
    Every real number in a state has every exponent finite, so rho(n) < rho_lim(state) strictly whenever the state
    has an inf coordinate, and rho(n) <= rho_lim always.
  * Prefix with r > 0 slots left: if rho_lim(prefix) > 2 and the prefix has inf coordinates, let N be minimal with
    rho(prefix with all inf coordinates := N) >= 2. Any primitive n extends a proper divisor = the prefix with its actual
    exponents, which must be deficient, so some inf coordinate is < N: branch on (coordinate, value < N).
    If the prefix is all finite and rho >= 2: pruned (a proper divisor is non-deficient). rho_lim == 2 with inf: EDGE (abort).
  * Next prime p with r slots left (p included): need rho_lim(prefix) * (p/(p-1))^r > 2 (the remaining factors are
    < p/(p-1) each), which bounds p.
  * Full prime set ("cone"): if rho_lim <= 2 with an inf coordinate, nothing. Otherwise N as above: either all inf
    coordinates are >= N, then the point with all of them = N divides n and is non-deficient, so n IS that point;
    or some inf coordinate equals a value v < N: recurse. Finite points are tested directly
    (non-deficient and n/p deficient for every p | n). Results are deduplicated.

Usage: enum_root.py K E [--base=3] [--budget=1000000] [--list] [--chunk=p2[,p3...]] [--last-range=LO,HI]
--last-range (session 201): the free prime right after the chunk is restricted to LO <= p < HI (splits a slow chunk
into disjoint ranges of its next prime; the union over a cover of [chunk's last prime + 1, inf) is the whole chunk).
Exit code 0 = no weird and no UNKNOWN, 1 = weird found, 2 = UNKNOWN / EDGE.
"""
import os
import sys

sys.dont_write_bytecode = True  # no __pycache__ in the repo
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'smooth43_check'))
from cone_check import witness  # noqa: E402  (independent of owf; checked in sessions 192-197)

sys.setrecursionlimit(10000)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):  # deterministic below 3.3e24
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


# Session 199 (v2): a coordinate is (p, a) with a >= 0 a fixed exponent, or a < 0 meaning "exponent >= -a, unbounded"
# (its rho is bounded by the supremum p/(p-1)). Exact integer pairs (num, den) instead of Fractions (profiled: 80 % of the time).
def rho_nd(st):
    num = den = 1
    for p, a in st:
        if a < 0:
            num *= p
            den *= p - 1
        else:
            num *= p ** (a + 1) - 1
            den *= (p - 1) * p ** a
    return num, den


def nondef(st):
    num, den = rho_nd(st)
    return num >= 2 * den


def setall(st, N):
    return tuple((p, N if a < 0 else a) for p, a in st)


def threshold(st, cap=10 ** 6):
    """Minimal N >= every lower bound with rho(st, unbounded := N) >= 2 (rho_lim(st) > 2 assumed)."""
    N = max([-a for _, a in st if a < 0] + [1])
    while not nondef(setall(st, N)):
        N += 1
        if N > cap:
            raise RuntimeError(f"threshold > {cap}: {st}")
    return N


def split_below(st, N):
    """Disjoint cover of {actual exponents in the cone, NOT all unbounded ones >= N}: the first unbounded coordinate
    (in order) whose value is < N takes each value v in [L, N-1]; the earlier unbounded ones get lower bound N."""
    out, cur = [], list(st)
    for i, (p, a) in enumerate(st):
        if a < 0:
            for v in range(-a, N):
                out.append(tuple(cur[:i]) + ((p, v),) + st[i + 1:])
            cur[i] = (p, -N)
    return out


class Run:
    def __init__(self, K, E, base, budget, chunk=(), last_range=None):
        self.K, self.E, self.base, self.budget = K, E, base, budget
        self.last_range = last_range  # session 201: (LO, HI) for the prime at position len(chunk) + 1, or None
        self.chunk = chunk  # session 199: fixes the first len(chunk) free primes (p_2, p_3, ...) to split a root into chunks
        self.found = {}  # n -> state
        self.stats = {'prefix_branch': 0, 'cones': 0, 'points': 0, 'maxwin': 0, 'edge': 0, 'dup': 0}

    def prime_dfs(self, st):
        r = self.K - len(st)
        if r == 0:
            self.stats['cones'] += 1
            self.cone(st)
            return
        num, den = rho_nd(st)
        has_inf = any(a < 0 for _, a in st)
        if num >= 2 * den:
            if not has_inf:
                return  # finite prefix already non-deficient: no primitive extension
            if num == 2 * den:
                self.stats['edge'] += 1
                print(f"EDGE prefix {st}", file=sys.stderr)
                return
            self.stats['prefix_branch'] += 1
            for sub in split_below(st, threshold(st)):  # the prefix (a proper divisor) must be deficient
                self.prime_dfs(sub)
            return
        p = st[-1][0] + 1
        if p % 2 == 0:
            p += 1
        first = p
        while num * p ** r > 2 * den * (p - 1) ** r:
            if is_prime(p) and (len(st) > len(self.chunk) or p == self.chunk[len(st) - 1]) and (
                    self.last_range is None or len(st) != len(self.chunk) + 1
                    or self.last_range[0] <= p < self.last_range[1]):
                self.prime_dfs(st + ((p, -1),))
            p += 2
        self.stats['maxwin'] = max(self.stats['maxwin'], p - first)

    def cone(self, st):
        if all(a >= 0 for _, a in st):
            self.point(st)
            return
        num, den = rho_nd(st)
        if num <= 2 * den:
            return  # every actual number is strictly below the supremum <= 2
        N = threshold(st)
        self.point(setall(st, N))  # all unbounded coordinates >= N: n must be exactly this point
        for sub in split_below(st, N):
            self.cone(sub)

    def point(self, st):
        self.stats['points'] += 1
        if not nondef(st):
            return
        for i, (p, a) in enumerate(st):  # primitive: n/p deficient for every p | n
            if a >= 1 and nondef(st[:i] + ((p, a - 1),) + st[i + 1:]):
                return
        n = 1
        for p, a in st:
            n *= p ** a
        if n in self.found:
            self.stats['dup'] += 1  # impossible with the disjoint split; counted as a self-check
        self.found[n] = st

    def run(self):
        self.prime_dfs(((self.base, self.E),))
        res = {}
        for n, st in sorted(self.found.items()):
            S = [p for p, _ in st]
            e = dict(st)
            w = witness(S, e, self.budget)
            res[n] = 'UNKNOWN' if w == 'UNKNOWN' else ('WEIRD' if w is None else 'pp')
        return res


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    opts = dict(a[2:].split('=', 1) if '=' in a else (a[2:], '1') for a in sys.argv[1:] if a.startswith('--'))
    K, E = int(args[0]), int(args[1])
    chunk = tuple(int(x) for x in opts['chunk'].split(',')) if 'chunk' in opts else ()
    lr = tuple(int(x) for x in opts['last-range'].split(',')) if 'last-range' in opts else None
    R = Run(K, E, int(opts.get('base', 3)), int(opts.get('budget', 10 ** 6)), chunk, lr)
    res = R.run()
    weird = [n for n, v in res.items() if v == 'WEIRD']
    unk = [n for n, v in res.items() if v == 'UNKNOWN']
    if 'list' in opts:
        for n, v in res.items():
            print(n, v, ' '.join(f"{p}^{a}" for p, a in R.found[n]))
    print(f"K={K} base={R.base}^{E} chunk={','.join(map(str, chunk)) or '-'}{'' if lr is None else f' last-range={lr[0]},{lr[1]}'}: primitive non-deficient {len(res)}, weird {len(weird)} {weird[:10]}, "
          f"unknown {len(unk)}, stats {R.stats}", flush=True)
    sys.exit(1 if weird else (2 if unk or R.stats['edge'] else 0))


if __name__ == '__main__':
    main()
