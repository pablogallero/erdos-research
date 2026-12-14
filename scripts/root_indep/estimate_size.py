#!/usr/bin/env python3
"""Session 204: SIZE ESTIMATE ONLY for enum_root.py chunks (how many primitive non-deficient numbers a chunk has).
Never evidence and never a ledger line: it samples. Used to decide whether root 3^1 of option H can be finished.

Same tree as enum_root.Run.prime_dfs (same prefix branching, same prime windows, same cone()), but a prime window
with more than FULL primes is not walked: it is cut into log-scale bins (factor BIN), the primes in each bin are
counted (exactly by a segment sieve if the bin is short, else by the integral of 1/ln t), K_PER_BIN random primes of
the bin are expanded, and their counts are scaled up (Knuth-style tree-size estimate, unbiased up to the slight bias of
"next prime after a random point"). Prefix-branching nodes with more than MAXSUB children expand MAXSUB random ones,
scaled. Leaves (cones) are counted exactly with enum_root's own cone().

Usage: estimate_size.py K E --chunk=p2,...  [--last-range=LO,HI] [--seed=1] [--reps=3] [--full=40] [--bin=4] [--k=2] [--maxsub=60]
Prints one line per repetition and the mean (estimated primitive non-deficient numbers and cones).
"""
import math
import os
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import enum_root as er  # noqa: E402

sys.setrecursionlimit(10000)


def sieve_small(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def primes_in(a, b):
    """Exact list of primes in [a, b) (segment sieve); only for short segments."""
    if b <= a:
        return []
    ps = sieve_small(int(math.isqrt(b)) + 1)
    seg = bytearray([1]) * (b - a)
    for p in ps:
        st = max(p * p, (a + p - 1) // p * p)
        if st < b:
            seg[st - a::p] = bytearray(len(seg[st - a::p]))
    return [a + i for i in range(b - a) if seg[i] and a + i >= 2]


def li_diff(a, b, steps=200):
    """Integral of 1/ln t over [a, b] (Simpson in u = ln t: integrand e^u / u)."""
    ua, ub = math.log(a), math.log(b)
    h = (ub - ua) / steps
    s = 0.0
    for i in range(steps + 1):
        u = ua + i * h
        w = 1 if i in (0, steps) else (4 if i % 2 else 2)
        s += w * math.exp(u) / u
    return s * h / 3


class Est(er.Run):
    def __init__(self, K, E, chunk, rng, full, binf, kpb, maxsub, lr=None):
        super().__init__(K, E, 3, 0, chunk, lr)
        self.rng, self.full, self.binf, self.kpb, self.maxsub = rng, full, binf, kpb, maxsub
        self.cones_est = 0.0
        self.maxtop = 0  # largest prime-window end met (sampled nodes only): sizes the last --last-range

    def cone_count(self, st):
        self.found = {}
        self.cone(st)
        return len(self.found)

    def pmax(self, num, den, r, first):
        """Largest p with num * p^r > 2 den (p-1)^r (the window condition of prime_dfs), or first-1 if none."""
        ok = lambda p: num * p ** r > 2 * den * (p - 1) ** r  # noqa: E731
        if not ok(first):
            return first - 1
        lo, hi = first, 2 * first
        while ok(hi):
            lo, hi = hi, 2 * hi
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid):
                lo = mid
            else:
                hi = mid
        return lo

    def est(self, st):
        r = self.K - len(st)
        if r == 0:
            self.cones_est += self._w
            return self.cone_count(st)
        num, den = er.rho_nd(st)
        has_inf = any(a < 0 for _, a in st)
        if num >= 2 * den:
            if not has_inf or num == 2 * den:
                return 0
            subs = er.split_below(st, er.threshold(st))
            if len(subs) > self.maxsub:
                pick = self.rng.sample(subs, self.maxsub)
                scale = len(subs) / self.maxsub
            else:
                pick, scale = subs, 1.0
            return scale * self.scaled(pick, scale)
        first = st[-1][0] + 1
        if len(st) - 1 < len(self.chunk):  # chunk prime fixed
            p = self.chunk[len(st) - 1]
            if p >= first and num * p ** r > 2 * den * (p - 1) ** r:
                return self.est(st + ((p, -1),))
            return 0
        top = self.pmax(num, den, r, first)
        if self.last_range is not None and len(st) == len(self.chunk) + 1:  # same restriction as enum_root --last-range
            first, top = max(first, self.last_range[0]), min(top, self.last_range[1] - 1)
        if top < first:
            return 0
        self.maxtop = max(self.maxtop, top)
        if top - first < 4 * 10 ** 5:
            ps = primes_in(first, top + 1)
            if len(ps) <= self.full:
                return self.scaled([st + ((p, -1),) for p in ps])
        total, a = 0.0, first
        while a <= top:
            b = min(top + 1, max(a + 1, int(a * self.binf)))
            if b - a < 4 * 10 ** 5:
                ps = primes_in(a, b)
                cnt = len(ps)
                pick = ps if cnt <= self.kpb else self.rng.sample(ps, self.kpb)
            else:
                cnt = li_diff(a, b)
                pick = []
                for _ in range(self.kpb):
                    x = self.rng.randrange(a, b) | 1
                    while not er.is_prime(x):
                        x += 2
                    if x < b:
                        pick.append(x)
            if pick and cnt:
                total += cnt / len(pick) * self.scaled([st + ((p, -1),) for p in pick], cnt / len(pick))
            a = b
        return total

    def scaled(self, sts, w=1.0):
        old = getattr(self, '_w', 1.0)
        self._w = old * w
        try:
            return sum(self.est(s) for s in sts)
        finally:
            self._w = old


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    opts = dict(a[2:].split('=', 1) if '=' in a else (a[2:], '1') for a in sys.argv[1:] if a.startswith('--'))
    K, E = int(args[0]), int(args[1])
    chunk = tuple(int(x) for x in opts['chunk'].split(',')) if 'chunk' in opts else ()
    reps = int(opts.get('reps', 3))
    lr = tuple(int(x) for x in opts['last-range'].split(',')) if 'last-range' in opts else None
    vals = []
    for i in range(reps):
        rng = random.Random(int(opts.get('seed', 1)) + i)
        R = Est(K, E, chunk, rng, int(opts.get('full', 40)), float(opts.get('bin', 4)), int(opts.get('k', 2)),
                int(opts.get('maxsub', 60)), lr)
        R._w = 1.0
        v = R.est(((3, E),))
        vals.append(v)
        print(f"rep {i}: est numbers {v:.0f}, est cones {R.cones_est:.0f}, points tested {R.stats['points']}, max window end {R.maxtop}", flush=True)
    m = sum(vals) / len(vals)
    print(f"ESTIMATE K={K} 3^{E} chunk={','.join(map(str, chunk))}{'' if lr is None else f' range={lr[0]},{lr[1]}'}: mean {m:.0f} (reps {', '.join(f'{v:.0f}' for v in vals)})")


if __name__ == '__main__':
    main()
