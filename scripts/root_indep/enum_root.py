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
    rho(prefix with every inf coordinate := max(its lower bound, N)) >= 2 (v2: := N >= every lower bound; v3 of
    session 203 takes the max per coordinate, a smaller N and fewer branches, same argument). Any primitive n extends a
    proper divisor = the prefix with its actual exponents, which must be deficient, so some inf coordinate is
    < max(L, N), i.e. in [L, N-1]: branch on (first such coordinate, value).
    If the prefix is all finite and rho >= 2: pruned (a proper divisor is non-deficient). rho_lim == 2 with inf: EDGE (abort).
  * Next prime p with r slots left (p included): need rho_lim(prefix) * (p/(p-1))^r > 2 (the remaining factors are
    < p/(p-1) each), which bounds p.
  * Full prime set ("cone"): if rho_lim <= 2 with an inf coordinate, nothing. Otherwise N as above: either every inf
    coordinate is >= max(L, N), then the point with each of them = max(L, N) divides n and is non-deficient, so n IS
    that point; or some inf coordinate equals a value v in [L, N-1]: recurse. Finite points are tested directly
    (non-deficient and n/p deficient for every p | n). Results are deduplicated.

Usage: enum_root.py K E [--base=3] [--budget=1000000] [--list] [--chunk=p2[,p3...]] [--last-range=LO,HI] [--count-only] [--upper [--refine[=W]]]
--last-range (session 201): the free prime right after the chunk is restricted to LO <= p < HI (splits a slow chunk
into disjoint ranges of its next prime; the union over a cover of [chunk's last prime + 1, inf) is the whole chunk).
Exit code 0 = no weird and no UNKNOWN, 1 = weird found, 2 = UNKNOWN / EDGE.
Session 203 (v3, after profiling): per-coordinate threshold point (12x fewer points), cached factors, incremental
primitivity test, and the mitm/hybrid greedy before witness() (same verdicts). 6-10x faster than v2 on heavy chunks;
the sorted outputs reproduce the v2 ledger sha on every re-run chunk.
Session 204: --last-range walks only [LO, HI) of the window (v3 tested every odd p of the whole window and filtered; same
primes reach the DFS, re-run range lines reproduce their ledger sha); --count-only prints the size only (no witness search,
never a ledger line). Sizing / planning / completeness: estimate_size.py, plan_splits.py, run_plan.sh, check_cover.py.
Session 214: --upper (off by default, so old ledger lines are unaffected) adds the other side of primitivity for the base:
a primitive n has n/base deficient, and every member of a state has rho(n/base) >= rho(base^(E-1) * the state's lower-bound
point), so such states are cut, and the next-prime walk starts at the first p whose child is not cut. Same output by
construction; checked equal with and without it on K = 4 roots 3^6..3^12 (56, 41, 18, 13, 5, 1, 0), K = 5 roots 3^22, 3^24
(9, 2) and K = 6 root 3^44 chunks 7,19 / 7,23 / 11 (0, 0, 0). It saves 20-50 % here: the window walk dominates.
Session 215: --refine[=W] (with --upper; W = 4 by default) replaces the walk over the LAST prime's window by a kd-tree
split of the state's unbounded exponents until each box's two-sided window is <= W wide (refine_last). Same output by
construction; checked equal (same sets of numbers) with and without it on K = 4 roots 3^1..3^12, K = 5 roots 3^1..3^3,
3^22, 3^24 and K = 6 root 3^44 chunks (for W = 64 and W = 4), and 7 ledger chunks of K = 6 root 3^1 reproduce their sha
(W = 64); 15x faster on K = 5 roots 3^22/3^24, 60-90x on K = 6 chunks 7,19 / 7,17 of 3^44 (W = 64; W = 4 about 2x faster still).
"""
import os
import sys

sys.dont_write_bytecode = True  # no __pycache__ in the repo
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'smooth43_check'))
import cone_check  # noqa: E402
from cone_check import witness, mitm_greedy, value, sigma  # noqa: E402  (independent of owf; checked in sessions 192-197)

sys.setrecursionlimit(10000)

REFINE_LMAX = 400  # session 215: --refine never splits an exponent lower bound beyond this (finite recursion)
TAIL = 300  # session 203: hybrid greedy finishes with an exact DFS once <= TAIL divisors <= the bound remain


def witness_fast(S, e, budget):
    """Session 203 (v3): same verdicts as cone_check.witness, about 5x faster. witness() builds and sorts every divisor
    <= E (profiled: 70 % of the run time). Its fast path is the plain greedy (largest unused proper divisor <= remainder);
    mitm_greedy runs that same greedy by bisection over two half-prime divisor lists (checked in s203: identical witness
    lists on 8 159 numbers). If it fails (about 1 in 5), the hybrid greedy (exact DFS on the last <= TAIL divisors) is
    tried; both return only witnesses re-checked by mitm_greedy's assert. Only if both fail is witness() called, so a
    weird or UNKNOWN verdict always comes from witness() itself."""
    n = value(S, e)
    E = sigma(S, e) - 2 * n
    if E > 0:
        w = mitm_greedy(S, e, n, E)
        if w is None:
            old = cone_check.DIVCAP  # mitm_greedy reads the module global as its hybrid threshold
            cone_check.DIVCAP = TAIL
            try:
                w = mitm_greedy(S, e, n, E, hybrid=True, budget=10 ** 5)
            finally:
                cone_check.DIVCAP = old
        if w is not None:
            return w
    return witness(S, e, budget)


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
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):  # deterministic below psi_12 = 3.18e23 (s248)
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
# Session 203 (v3): the per-coordinate factors are cached (profiled: rho_nd recomputing p**(a+1) was 45 % of the time).
_FAC = {}


def fac(p, a):
    r = _FAC.get((p, a))
    if r is None:
        r = (p, p - 1) if a < 0 else (p ** (a + 1) - 1, (p - 1) * p ** a)
        _FAC[(p, a)] = r
    return r


def rho_nd(st):
    num = den = 1
    for p, a in st:
        x, y = fac(p, a)
        num *= x
        den *= y
    return num, den


def nondef(st):
    num, den = rho_nd(st)
    return num >= 2 * den


def setall(st, N):
    """Session 203 (v3): unbounded coordinate with lower bound L := max(L, N) (v2 used N >= every L for all of them).
    This point lies in the cone and is coordinatewise <= every cone point whose unbounded coordinates are all >= max(L, N)."""
    return tuple((p, max(-a, N) if a < 0 else a) for p, a in st)


def threshold(st, cap=10 ** 6):
    """Minimal N >= 1 with rho(setall(st, N)) >= 2 (rho_lim(st) > 2 assumed; rho(setall(st, N)) is non-decreasing in N).
    v3: N may be below some lower bounds (those coordinates then stay at their bound). Doubling + bisection."""
    if nondef(setall(st, 1)):
        return 1
    lo, hi = 1, 2  # invariant: setall(st, lo) deficient
    while not nondef(setall(st, hi)):
        lo, hi = hi, 2 * hi
        if hi > 2 * cap:
            raise RuntimeError(f"threshold > {cap}: {st}")
    while hi - lo > 1:  # setall(st, lo) deficient, setall(st, hi) non-deficient
        mid = (lo + hi) // 2
        if nondef(setall(st, mid)):
            hi = mid
        else:
            lo = mid
    return hi


def split_below(st, N):
    """Disjoint cover of {actual exponents in the cone, NOT all unbounded ones >= max(L, N)}: the first unbounded
    coordinate (in order) whose value is < max(L, N) (i.e. in [L, N-1]) takes each such value v; the earlier unbounded
    ones get lower bound max(L, N). Every branch fixes one more coordinate, so the recursion terminates."""
    out, cur = [], list(st)
    for i, (p, a) in enumerate(st):
        if a < 0:
            for v in range(-a, N):
                out.append(tuple(cur[:i]) + ((p, v),) + st[i + 1:])
            cur[i] = (p, -max(-a, N))
    return out


class Run:
    def __init__(self, K, E, base, budget, chunk=(), last_range=None):
        self.K, self.E, self.base, self.budget = K, E, base, budget
        self.last_range = last_range  # session 201: (LO, HI) for the prime at position len(chunk) + 1, or None
        self.chunk = chunk  # session 199: fixes the first len(chunk) free primes (p_2, p_3, ...) to split a root into chunks
        self.found = {}  # n -> state
        self.stats = {'prefix_branch': 0, 'cones': 0, 'points': 0, 'maxwin': 0, 'edge': 0, 'dup': 0}
        self.upper = False  # session 214: --upper prunes states whose members all have n/base non-deficient (same output)
        self.refine = 0  # session 215: --refine[=W] (needs --upper): split the last prime's state until its window is <= W wide

    def upper_prune(self, st):
        """Session 214 (--upper, off by default): every member n of the state has n/base non-deficient, so none is primitive.
        rho is non-decreasing in each exponent and further primes only raise it, so every member has
        rho(n/base) >= rho(base^(E-1) * the state's lower-bound point); if that point is non-deficient, prune."""
        if not self.upper:
            return False
        low = ((self.base, self.E - 1),) + tuple((p, -a if a < 0 else a) for p, a in st[1:])
        if nondef(low):
            self.stats['upper'] = self.stats.get('upper', 0) + 1
            return True
        return False

    def prime_dfs(self, st):
        if self.upper_prune(st):
            return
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
        hi = None
        if self.last_range is not None and len(st) == len(self.chunk) + 1:
            # s204: walk only [LO, HI) of the window (v3 tested is_prime on the whole window and filtered afterwards;
            # same primes reach prime_dfs, so the same outputs, but a range item no longer pays for the full window)
            p, hi = max(p, self.last_range[0] | 1), self.last_range[1]
        if self.upper:
            # s214: a child (st + (p, >=1)) is cut by upper_prune iff rho(base^(E-1) * low point) * (p+1)/p >= 2,
            # i.e. iff p <= nl / (2 dl - nl) (2 dl > nl, since upper_prune(st) passed). Skip those p: same output.
            nl, dl = rho_nd(((self.base, self.E - 1),) + tuple((q, -a if a < 0 else a) for q, a in st[1:]))
            pl = nl // (2 * dl - nl) + 1
            if pl % 2 == 0:
                pl += 1
            if p < pl:
                p = first = pl
            if r == 1 and self.refine and has_inf:
                self.refine_last(st)
                return
        self.walk(st, num, den, r, p, first, hi)

    def walk(self, st, num, den, r, p, first, hi):
        while num * p ** r > 2 * den * (p - 1) ** r and (hi is None or p < hi):
            if is_prime(p) and (len(st) > len(self.chunk) or p == self.chunk[len(st) - 1]) and (
                    self.last_range is None or len(st) != len(self.chunk) + 1
                    or self.last_range[0] <= p < self.last_range[1]):
                self.prime_dfs(st + ((p, -1),))
            p += 2
        self.stats['maxwin'] = max(self.stats['maxwin'], p - first)

    def last_window(self, st):
        """Session 215 (--refine): the window [lo, hi) of the LAST free prime for the state st (one slot left).
        lo: below it the child st + (p, >=1) is cut by upper_prune (as in prime_dfs, s214); hi: from it on,
        rho_lim(st) * p/(p-1) <= 2, so every member of the child is deficient (the loop condition of walk(), r = 1)."""
        p = st[-1][0] + 1
        if p % 2 == 0:
            p += 1
        num, den = rho_nd(st)  # num < 2 den here (a sub-box has rho_lim <= its parent's)
        # num * p > 2 den (p - 1)  <=>  p * (2 den - num) < 2 den  <=>  p < hi := ceil(2 den / (2 den - num))
        hi = -(-2 * den // (2 * den - num))
        nl, dl = rho_nd(((self.base, self.E - 1),) + tuple((q, -a if a < 0 else a) for q, a in st[1:]))
        if nl >= 2 * dl:
            return hi, hi, num, den  # the whole box is cut by upper_prune: empty window
        pl = nl // (2 * dl - nl) + 1
        if pl % 2 == 0:
            pl += 1
        return max(p, pl), hi, num, den

    def refine_last(self, st):
        """Session 215 (--refine=W, off by default; needs --upper): one slot left. While the two-sided window [lo, hi) of
        the last prime (last_window) is wider than W, split the unbounded coordinate (p, >=L) with the largest uncertainty
        of rho (smallest p^(L+1)) into the exact (p, L) and (p, >=L+1), kd-tree style; then walk each box's window.
        The split is done only while the box with every coordinate at its lower bound has a window <= width/2 (always
        true on deep roots, where the window of an exact box has width about 1; on shallow roots it stops at once),
        and only for L < REFINE_LMAX, so the recursion is finite. The boxes partition the state's members, and for
        each box the primes outside its window give no primitive non-deficient member, so the output is the same as
        the plain walk; only the work changes (each prime of a wide window used to get its own cone).
        A first version (split only when one step shrinks the window by 10 %) stalled: the top of the window needs
        every exponent large at once, which no single split shows."""
        if self.upper_prune(st):
            return
        lo, hi, num, den = self.last_window(st)
        assert num < 2 * den, st
        width = hi - lo
        if width > self.refine:
            infs = [(p ** (1 - a), i) for i, (p, a) in enumerate(st[1:], 1) if a < 0 and -a < REFINE_LMAX]
            if infs:
                l0, h0 = self.last_window(tuple((p, -a if a < 0 else a) for p, a in st))[:2]
                if h0 - l0 <= width // 2:
                    i = min(infs)[1]
                    p, L = st[i][0], -st[i][1]
                    self.stats['refine'] = self.stats.get('refine', 0) + 1
                    self.refine_last(st[:i] + ((p, L),) + st[i + 1:])
                    self.refine_last(st[:i] + ((p, -(L + 1)),) + st[i + 1:])
                    return
        if lo < hi:
            self.walk(st, num, den, 1, lo, lo, None)

    def cone(self, st):
        if self.upper_prune(st):
            return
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
        num, den = rho_nd(st)
        if num < 2 * den:
            return
        for p, a in st:  # primitive: n/p deficient for every p | n
            if a >= 1:  # s203: rho(n/p) = rho(n) * fac(p, a-1) / fac(p, a), one factor changed (no full recomputation)
                x1, y1 = fac(p, a)
                x0, y0 = fac(p, a - 1)
                if num * x0 * y1 >= 2 * den * y0 * x1:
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
            w = witness_fast(S, e, self.budget)
            res[n] = 'UNKNOWN' if w == 'UNKNOWN' else ('WEIRD' if w is None else 'pp')
        return res


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    opts = dict(a[2:].split('=', 1) if '=' in a else (a[2:], '1') for a in sys.argv[1:] if a.startswith('--'))
    K, E = int(args[0]), int(args[1])
    chunk = tuple(int(x) for x in opts['chunk'].split(',')) if 'chunk' in opts else ()
    lr = tuple(int(x) for x in opts['last-range'].split(',')) if 'last-range' in opts else None
    R = Run(K, E, int(opts.get('base', 3)), int(opts.get('budget', 10 ** 6)), chunk, lr)
    R.upper = 'upper' in opts
    if 'refine' in opts:  # session 215; a bare --refine means W = 4 (timed best of 64/16/4/1 on chunk 7,13 of 3^44)
        R.refine = 4 if '--refine' in sys.argv[1:] else int(opts['refine'])
        assert R.upper and R.refine >= 1, '--refine needs --upper and W >= 1'
    if 'count-only' in opts:  # session 204: size estimate only (no witness search); NEVER a ledger line
        R.prime_dfs(((R.base, E),))
        print(f"COUNT-ONLY K={K} base={R.base}^{E} chunk={','.join(map(str, chunk)) or '-'}"
              f"{'' if lr is None else f' last-range={lr[0]},{lr[1]}'}: primitive non-deficient {len(R.found)}, stats {R.stats}", flush=True)
        sys.exit(0)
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
