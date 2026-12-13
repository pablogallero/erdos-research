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

Usage: cone_check.py P [WITNESS_BUDGET] [NODE_BUDGET] [--list] [--with2] [--ckpt=FILE.gz] [--resume] [--memgb=G]
Output: per-P summary line, and the list of witnesses if --list is given.
--ckpt=FILE.gz (session 193): after every support size k, rewrite FILE.gz with all witnesses found so far and a
  header line "# done k". --resume reloads it and continues with size k+1 (the stats of the earlier sizes are not kept;
  the witnesses are re-checked as pseudoperfect on load, so a corrupted checkpoint cannot hide a weird number).
--divcap=N (session 194): max divisors generated per witness leaf (default 4e6); above it the leaf is UNKNOWN, logged, kept
  in the checkpoint as a 'B' line. Checkpoints are still written with UNKNOWNs (only a WEIRD leaf stops them).
--trust-ckpt (session 194): on --resume, check only non-deficiency of the loaded witnesses (the full re-check of 21 000+
  witnesses took > 15 min); the witness lists must then be re-checked separately with verify_witnesses.py.
--only-log=FILE (session 196): with --only, append every new witness to FILE at once and reload FILE on restart
  (those leaves are then 'covered'), so a timed-out --only run resumes instead of starting over.
--only=k:i (session 194): with --resume, re-run only support number i (1-based) of size k against the loaded witnesses,
  print its new witnesses; used for supports recorded as 'B UNKNOWN-MEMORY'.
--memgb=G: address-space limit; on MemoryError the current support is reported as UNKNOWN instead of a silent kill.
"""
import gzip
import os
import resource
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


DIVCAP = 4 * 10 ** 6  # session 194: max divisors <= E generated per leaf (memory); above it the leaf is 'UNKNOWN' (logged)


def mitm_greedy(S, e, n, E, hybrid=False, budget=10 ** 6):
    """Session 194, for leaves with too many divisors: the same plain greedy as the fast path of witness() (largest unused
    proper divisor <= remainder), but each step finds that divisor by meet-in-the-middle over two halves of the primes
    (sorted divisor lists of each half + bisect), so the full divisor list is never built. Returns a re-checked witness
    list or None (greedy failed: the caller reports UNKNOWN)."""
    import bisect
    T = sorted(S, key=lambda q: -(e[q] + 1))
    A_, B_ = T[0::2], T[1::2]

    def divs(Q):
        ds = [1]
        for q in Q:
            ds = [d * q ** k for d in ds for k in range(e[q] + 1) if d * q ** k <= E]
        return sorted(ds)
    A, B = divs(A_), divs(B_)
    if len(A) * len(B) and (len(A) > 3 * 10 ** 6 or len(B) > 3 * 10 ** 6):
        return None
    out, x, lim = [], E, min(E, n - 1)  # lim: next divisor must be <= lim (distinct, decreasing)
    while x > 0:
        bound = min(x, lim)
        if hybrid:  # once few divisors <= bound remain, finish with the exact DFS of witness() on them
            cnt = sum(bisect.bisect_right(B, bound // a) for a in A if a <= bound)
            if cnt <= DIVCAP:
                ds = sorted((a * b for a in A if a <= bound for b in B[:bisect.bisect_right(B, bound // a)]), reverse=True)
                tail = subset_dfs(ds, x, budget)
                if tail is None or tail == 'UNKNOWN':
                    return None
                out += tail
                x = 0
                break
        best = 0
        for a in A:
            if a > bound:
                break
            j = bisect.bisect_right(B, bound // a) - 1
            if j >= 0 and a * B[j] > best:
                best = a * B[j]
                if best == bound:
                    break
        if best == 0:
            return None
        out.append(best)
        x -= best
        lim = best - 1
        if len(out) > 10 ** 5:
            return None
    assert len(set(out)) == len(out) and sum(out) == E and all(n % d == 0 and d < n for d in out)
    return out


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
            if len(nxt) > DIVCAP:
                r = mitm_greedy(S, e, n, E)
                if r is None:
                    r = mitm_greedy(S, e, n, E, hybrid=True, budget=budget)
                tag = 'greedy OK' if r is not None else 'UNKNOWN'
                print(f"#   BIG leaf (> {DIVCAP} divisors <= E), meet-in-the-middle {tag}: " + ' '.join(f"{q}^{e[q]}" for q in S),
                      file=sys.stderr, flush=True)
                return r if r is not None else 'UNKNOWN'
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
    out = subset_dfs(ds, E, budget)
    if out is None or out == 'UNKNOWN':
        return out
    assert len(set(out)) == len(out) and sum(out) == E and all(n % d == 0 and d < n for d in out)
    return out


def subset_dfs(ds, E, budget):
    """Exact DFS: subset of the distinct decreasing list ds summing to E; None if none, 'UNKNOWN' on budget."""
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
        self.log = None      # --only-log: file object; every new witness is appended + flushed at once

    def weird(self):
        return any(b[0] == 'WEIRD' for b in self.bad)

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
            if self.log is not None:
                self.log.write('W ' + ' '.join(f"{p}^{a}" for p, a in sorted(e.items())) + '\n')
                self.log.flush()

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
    opt = {a.split('=', 1)[0]: a.split('=', 1)[1] for a in sys.argv[1:] if a.startswith('--') and '=' in a}
    if '--memgb' in opt:
        lim = int(float(opt['--memgb']) * 2 ** 30)
        resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
    global DIVCAP
    if '--divcap' in opt:
        DIVCAP = int(float(opt['--divcap']))
    ckpt = opt.get('--ckpt')
    R = Run(wbudget, nbudget)
    nsupp = 0
    kstart = 3
    iskip = 0  # supports of size kstart already done (mid-size checkpoint)
    if ckpt and '--resume' in sys.argv and os.path.exists(ckpt):
        with gzip.open(ckpt, 'rt') as f:
            for line in f:
                if line.startswith('# done '):
                    kstart = int(line.split()[2]) + 1
                elif line.startswith('# at '):
                    iskip = int(line.split()[3])
                elif line.startswith('W '):
                    w = {int(t.split('^')[0]): int(t.split('^')[1]) for t in line.split()[1:]}
                    S = sorted(w)
                    assert sigma(S, w) >= 2 * value(S, w), line
                    if '--trust-ckpt' not in sys.argv:
                        assert witness(S, w, wbudget) not in (None, 'UNKNOWN'), line
                    R.W.append(w)
                elif line.startswith('B '):
                    tag, rest = line[2:].rstrip('\n').split(' ', 1)
                    R.bad.append((tag, rest.strip("'")))
                    R.stats['unknown'] += 1
        nsupp = sum(1 for k in range(3, kstart) for _ in combinations(primes, k))
        nsupp += iskip
        print(f"# resumed: sizes < {kstart} done (+{iskip} of size {kstart}), {len(R.W)} witnesses loaded"
              f"{' (non-deficiency only, --trust-ckpt)' if '--trust-ckpt' in sys.argv else ', all re-checked'}",
              file=sys.stderr, flush=True)

    def save(kdone, at=None):
        tmp = ckpt + '.tmp'
        with gzip.open(tmp, 'wt') as f:
            f.write(f"# done {kdone}\n")
            if at is not None:
                f.write(f"# at {kdone + 1} {at}\n")
            for w in R.W:
                f.write('W ' + ' '.join(f"{p}^{a}" for p, a in sorted(w.items())) + '\n')
            for b in R.bad:  # UNKNOWN leaves/supports (never WEIRD: no checkpoint is written then)
                f.write(f"B {b[0]} {b[1]}\n")
        os.replace(tmp, ckpt)

    def rss_mb():
        try:
            with open('/proc/self/status') as f:
                for line in f:
                    if line.startswith('VmRSS'):
                        return int(line.split()[1]) // 1024
        except OSError:
            pass
        return -1

    import time
    if '--only' in opt:  # session 194: re-run ONE support (size k, 1-based index i) against the loaded witnesses; no checkpoint
        k, i = map(int, opt['--only'].split(':'))
        S = list(combinations(primes, k))[i - 1]
        R.bad = []
        R.stats['unknown'] = 0
        nw = len(R.W)
        olog = opt.get('--only-log')  # session 196: resumable --only (witnesses appended as found, reloaded on restart)
        if olog:
            nold = 0
            if os.path.exists(olog):
                with open(olog) as f:
                    for line in f:
                        if line.startswith('W ') and line.endswith('\n'):  # a torn last line is ignored
                            w = {int(t.split('^')[0]): int(t.split('^')[1]) for t in line.split()[1:]}
                            assert set(w) <= set(S) and sigma(sorted(w), w) >= 2 * value(sorted(w), w), line
                            R.W.append(w)
                            nold += 1
            print(f"# --only-log: {nold} witnesses reloaded from {olog} (re-check them with verify_witnesses.py)",
                  file=sys.stderr, flush=True)
            R.log = open(olog, 'a')
        R.cur = [w for w in R.W if set(w) <= set(S)]
        t0 = time.time()
        try:
            R.cone(list(S), {p: 1 for p in S}, frozenset())
        except MemoryError:
            R.bad.append(('UNKNOWN-MEMORY', S))
        print(f"ONLY |S|={k} #{i} {S}: {time.time() - t0:.0f}s new_witnesses={len(R.W) - nw} bad={R.bad} rss={rss_mb()}MB "
              + ' '.join(f"{a}={v}" for a, v in R.stats.items()))
        for w in R.W[nw:]:
            print('W', ' '.join(f"{p}^{a}" for p, a in sorted(w.items())))
        sys.exit(1 if R.bad else 0)
    tsave = time.time()
    for k in range(kstart, len(primes) + 1):
        nk = 0
        for S in combinations(primes, k):
            if k == kstart and nk < iskip:
                nk += 1
                continue
            nsupp += 1
            nk += 1
            R.cur = [w for w in R.W if set(w) <= set(S)]
            t0 = time.time()
            try:
                R.cone(list(S), {p: 1 for p in S}, frozenset())
            except MemoryError:
                R.cur = []
                R.stats['unknown'] += 1
                R.bad.append(('UNKNOWN-MEMORY', S))
                print(f"# MemoryError on support {S}", file=sys.stderr, flush=True)
            if time.time() - t0 > 60:
                print(f"#   slow support #{nk} {S}: {time.time() - t0:.0f}s, witnesses={len(R.W)}", file=sys.stderr, flush=True)
            if ckpt and not R.weird() and k >= 9 and time.time() - tsave > 120:
                save(k - 1, nk)  # supports 0..nk-1 of size k are done
                tsave = time.time()
            if k >= 9 and nk % 25 == 0:
                print(f"#   |S|={k}: {nk} supports, witnesses={len(R.W)} rss={rss_mb()}MB", file=sys.stderr, flush=True)
        # partial progress (all supports of size <= k done), so that a timed-out run still says how far it got
        print(f"# done |S|<={k}: supports={nsupp} witnesses={len(R.W)} bad={len(R.bad)} rss={rss_mb()}MB",
              file=sys.stderr, flush=True)
        if ckpt and not R.weird():
            save(k)
            tsave = time.time()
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
