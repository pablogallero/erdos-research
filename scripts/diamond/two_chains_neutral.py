#!/usr/bin/env python3
"""Tests for notes/two-chains-neutral.md (session 274; needs python-sat, imports two_chains_system.py).

Systems and notation as in two_chains_system.py. Random systems on [N] with at most MOST sets (MOST = 0: no limit).

  labels N COUNT MOST   label every pair (T, B) of disjoint non-empty sets with -G (G blocks some X with X & (T u B) = T)
                        or +G (the same for B): is there a labelling, odd under T <-> B, without -G and +G at nested
                        pairs?  (Such a labelling gives N - 1 sets by Tucker's lemma.)
  blocks N COUNT MOST   the blocks of the Lean theorem IsSystem.exists_block: p < q and members whose clauses on the
                        points between p and q are minimal unsatisfiable and use all of them; how many of them also act
                        before p and after q
  gaps N COUNT MOST     dimension d of the functions with sum 0 on [N] and on every member, against the number of
                        unsatisfiable gaps between consecutive points of the union of their supports
  cuts N                is there a system with at most N - 2 sets that satisfies all the cut conditions (*) of the note?
                        And without the two cuts that only say "at most N - 2 sets"?
  clover N COUNT MOST   the same d on systems that satisfy the stronger cut condition (**) of the note: is it always 0?
  whole N COUNT MOST    systems with d >= 1: is there an interval I and members (upper ones that contain [N] - I, lower ones
                        inside I) that are minimal unsatisfiable and use all points of I?  (Exhaustive, slow for N >= 7.)
  middle N COUNT MOST   the middle statement of the note: for every interval (p, q) != (0, N + 1) whose members (as in whole) are
                        unsatisfiable, at least q - p - [p = 0] - [q = N + 1] members act neither inside [p] nor on sets
                        that contain [q - 1] (surplus >= 0).  Counted apart for the shortest intervals (those that contain
                        no other one); also the straddlers: members that act there and also between p and q
  deficiency N COUNT MOST   systems with d >= 1: is there a set S with dim L(S) >= 1 and
                        #(members that contain or miss S) - (N - |S|) >= dim L(S)?  (L(S): the functions of "gaps" that
                        vanish outside S.)
  bare N                condition (1) left out: are there two families with N - 2 sets that satisfy (2)?
  nested N M            is there a "generalised system" of M labels with U_i <= D_i (instead of U_i = D_i or one role)?
"""
import random
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from two_chains_system import (CardEnc, EncType, Cadical153, System, at_most, initial, last_gap, mex,  # noqa: E402
                               second_run, show)


def subsets(S):
    X = S
    while True:
        yield X
        if not X:
            return
        X = (X - 1) & S


def systems(N, count, most, seed=5, S=None):
    rng, seen = random.Random(seed), set()
    S = S or System(N, Cadical153())
    if most:
        at_most(S, most)
    for _ in range(count):
        fixed = rng.sample(S.out, min(rng.randint(0, 3), len(S.out)))
        if not S.s.solve(assumptions=[rng.choice((S.U, S.D))[X] * rng.choice((1, 1, -1)) for X in fixed]):
            continue
        m = S.s.get_model()
        up, dn = ({X for X in S.out if m[V[X] - 1] > 0} for V in (S.U, S.D))
        key = tuple(sorted(up)), tuple(sorted(dn))
        if key not in seen:
            seen.add(key)
            yield up, dn


def names(F):
    return [show(X) for X in sorted(F)]


def labels(N, up, dn):
    full = (1 << N) - 1
    acts = {X: set() if initial(X) else
            {U for U in up if not X & ~U and mex(U) < X.bit_length()} |
            {D for D in dn if not D & ~X and D.bit_length() > mex(X)} for X in range(1, full)}
    pairs = [(T, B) for T in range(1, full) for B in range(1, full) if not T & B]
    reach = {(T, B): set().union(*(acts[T | e] for e in subsets(full & ~(T | B)))) for T, B in pairs}
    s, lit, n = Cadical153(), {}, 0
    for T, B in pairs:
        if T > B:
            continue
        clause = []
        for G, e in {(G, -1) for G in reach[T, B]} | {(G, 1) for G in reach[B, T]}:
            n += 1
            lit[T, B, G, e] = lit[B, T, G, -e] = n
            clause.append(n)
        s.add_clause(clause)
    for T, B in pairs:
        for T1 in subsets(T):
            for B1 in subsets(B):
                if T1 and B1 and (T1, B1) != (T, B):
                    for G in up | dn:
                        for e in (1, -1):
                            x, y = lit.get((T, B, G, e)), lit.get((T1, B1, G, -e))
                            if x and y:
                                s.add_clause([-x, -y])
    return s.solve()


def unsat(clauses, inner):
    """clauses: (role, set of variables); U: some variable is out of y; D: some variable is in y  (y = [inner] - X)"""
    return all(any(not (inner & ~y) & R if r == 'U' else not R & y for r, R in clauses) for y in subsets(inner))


def blocks(N, up, dn):
    for p in range(1, N - 1):
        for q in range(p + 2, N + 1):
            inner = ((1 << (q - 1)) - 1) & ~((1 << p) - 1)
            P, Q = 1 << (p - 1), 1 << (q - 1)
            cl = [(G, 'U', inner & ~G) for G in up if G & P and G & Q and p < mex(G) < q]
            cl += [(G, 'D', inner & G) for G in dn if not G & (P | Q) and p < G.bit_length() < q]
            if not unsat([c[1:] for c in cl], inner):
                continue
            for k in range(1, len(cl) + 1):
                for c in combinations(cl, k):
                    d = [x[1:] for x in c]
                    used = 0
                    for _, R in d:
                        used |= R
                    if used == inner and unsat(d, inner) and not any(unsat(d[:i] + d[i + 1:], inner) for i in range(k)):
                        yield p, q, c


def acts_before(p, up, dn):
    """members that block some non-initial X inside [p]"""
    return {G for X in range(1, 1 << p) if not initial(X) for G in
            [U for U in up if not X & ~U and mex(U) < X.bit_length()] +
            [D for D in dn if not D & ~X and D.bit_length() > mex(X)]}


def acts_after(q, N, up, dn):
    """members that block some non-initial X that contains [q - 1]"""
    low = (1 << (q - 1)) - 1
    return {G for e in subsets(((1 << N) - 1) & ~low) if not initial(low | e) for X in [low | e] for G in
            [U for U in up if not X & ~U and mex(U) < X.bit_length()] +
            [D for D in dn if not D & ~X and D.bit_length() > mex(X)]}


def kernel(rows, n):
    A, piv = [[Fraction(x) for x in r] for r in rows], []
    for c in range(n):
        r = len(piv)
        k = next((i for i in range(r, len(A)) if A[i][c]), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                A[i] = [x - A[i][c] * y for x, y in zip(A[i], A[r])]
        piv.append(c)
    for c in range(n):
        if c not in piv:
            v = [Fraction(int(i == c)) for i in range(n)]
            for i, p in enumerate(piv):
                v[p] = -A[i][c]
            yield v


def functions(N, members, S):
    """the functions on S with sum 0 on S and on the trace of every member"""
    pts = [i for i in range(N) if S >> i & 1]
    return list(kernel([[1] * len(pts)] + [[X >> i & 1 for i in pts] for X in members], len(pts)))


def clover_system(N):
    S = System(N, Cadical153())
    both, up_only, dn_only = {}, {}, {}
    for X in S.out:
        both[X], up_only[X], dn_only[X] = S.new(), S.new(), S.new()
        for c in ([-both[X], S.U[X]], [-both[X], S.D[X]], [-S.U[X], S.D[X], up_only[X]], [-S.D[X], S.U[X], dn_only[X]]):
            S.s.add_clause(c)
    for j in range(2, N):
        A = [-both[X] for X in S.out if second_run(X) <= j <= last_gap(X)]
        B = [up_only[X] for X in S.out if mex(X) < j < second_run(X)]
        B += [dn_only[X] for X in S.out if last_gap(X) < j < X.bit_length()]
        enc = CardEnc.atmost(lits=A + B, bound=len(A) - 1, top_id=S.top, encoding=EncType.seqcounter)
        S.top = max(S.top, enc.nv)
        for c in enc.clauses:
            S.s.add_clause(c)
    return S


def whole(N, up, dn):
    full = (1 << N) - 1
    cl = [('U', full & ~G) for G in up] + [('D', G) for G in dn]
    holes = False
    for p in range(N + 1):
        for q in range(p + 2, N + 2):
            inner = ((1 << (q - 1)) - 1) & ~((1 << p) - 1)
            c = [x for x in cl if not x[1] & ~inner]
            if (p, q) == (0, N + 1) or not c or not unsat(c, inner):
                continue
            holes = True
            for k in range(2, len(c) + 1):
                for d in combinations(c, k):
                    used = 0
                    for _, R in d:
                        used |= R
                    if used == inner and unsat(d, inner) and not any(unsat(d[:i] + d[i + 1:], inner) for i in range(k)):
                        return 'yes'
    return 'only with unused points' if holes else 'no unsatisfiable members inside an interval'


def middle(N, up, dn):
    """(p, q, surplus, straddlers) for every unsatisfiable interval"""
    full = (1 << N) - 1
    cl = [('U', full & ~G) for G in up] + [('D', G) for G in dn]
    for p in range(N + 1):
        for q in range(p + 2, N + 2):
            inner = ((1 << (q - 1)) - 1) & ~((1 << p) - 1)
            c = [x for x in cl if not x[1] & ~inner]
            if (p, q) != (0, N + 1) and c and unsat(c, inner):
                out = (acts_before(p, up, dn) if p else set()) | (acts_after(q, N, up, dn) if q <= N else set())
                low, inside = (1 << max(p - 1, 0)) - 1, set()
                for e in subsets(((1 << min(q, N)) - 1) & ~low):          # the sets X with [p - 1] <= X <= [q]
                    X = low | e
                    if X and not initial(X):
                        inside |= {U for U in up if not X & ~U and mex(U) < X.bit_length()}
                        inside |= {D for D in dn if not D & ~X and D.bit_length() > mex(X)}
                yield p, q, len((up | dn) - out) - (q - p - (p == 0) - (q == N + 1)), len(inside & out)


def deficiency(N, members):
    """the greatest (#(members that contain or miss S) - (N - |S|)) - dim L(S) over the sets S with L(S) != 0"""
    best = -N
    for S in range(1, 1 << N):
        h = sum(G & S in (0, S) for G in members) - N + bin(S).count('1')
        if h > best:
            dim = len(functions(N, members, S))
            if dim:
                best = max(best, h - dim)
    return best


def gaps(N, up, dn):
    L = functions(N, up | dn, (1 << N) - 1)
    pts = [i + 1 for i in range(N) if any(v[i] for v in L)]
    W = sum(1 << (p - 1) for p in pts)
    bad = 0
    for s, t in zip(pts, pts[1:]):
        gap = ((1 << (t - 1)) - 1) & ~((1 << s) - 1)
        cl = [('U', gap & ~G) for G in up if G & W == W and s < mex(G) < t]
        cl += [('D', gap & G) for G in dn if not G & W and s < G.bit_length() < t]
        bad += unsat(cl, gap)
    return len(L), bad


def cut_system(N, extreme):
    S = System(N, Cadical153())
    act, up_only, dn_only = {}, {}, {}

    def some(clause):
        v = S.new()
        for c in clause:
            S.s.add_clause(c + [v])
        return v

    def most(lits, b):
        if b == 0:
            for x in lits:
                S.s.add_clause([-x])
        elif len(lits) > b:
            enc = CardEnc.atmost(lits=lits, bound=b, top_id=S.top, encoding=EncType.seqcounter)
            S.top = max(S.top, enc.nv)
            for c in enc.clauses:
                S.s.add_clause(c)
    for X in S.out:
        u, d = S.U[X], S.D[X]
        act[X], up_only[X], dn_only[X] = some([[-u], [-d]]), some([[-u, d]]), some([[-d, u]])
    for k in range(1, N):
        if extreme or k <= N - 2:
            most([act[X] for X in S.out if last_gap(X) <= k] +
                 [up_only[X] for X in S.out if mex(X) <= k < last_gap(X)], k - 1)
        if extreme or k >= 2:
            most([act[X] for X in S.out if second_run(X) > k] +
                 [dn_only[X] for X in S.out if second_run(X) <= k < X.bit_length()], N - k - 1)
    return S


class Bare:
    """the variables and the clauses (2) of System, without (1)"""

    def __init__(self, N):
        self.s, self.top = Cadical153(), 0
        self.out = [X for X in range(1, 1 << N) if not initial(X)]
        self.U, self.D = {X: self.new() for X in self.out}, {X: self.new() for X in self.out}
        for X in self.out:
            self.s.add_clause([self.U[W] for W in self.out if not X & ~W and mex(W) < X.bit_length()] +
                              [self.D[T] for T in self.out if not T & ~X and T.bit_length() > mex(X)])

    def new(self):
        self.top += 1
        return self.top


def nested(N, m):
    s, top, pts = Cadical153(), [0], range(1, N + 1)

    def new():
        top[0] += 1
        return top[0]
    u, d = ([{p: new() for p in pts} for _ in range(m)] for _ in range(2))
    for i in range(m):
        for p in pts:
            s.add_clause([-u[i][p], d[i][p]])
        for j in range(m):
            if i != j:                                   # D_i <= U_j  =>  max D_i < mex U_j
                out = []
                for p in pts:
                    w = new()
                    s.add_clause([-w, d[i][p]])
                    s.add_clause([-w, -u[j][p]])
                    out.append(w)
                for q in pts:
                    for p in range(1, q):
                        s.add_clause(out + [u[j][p], -d[i][q]])
    for X in range(1, 1 << N):
        if initial(X):
            continue
        has, clause = [X >> (x - 1) & 1 for x in pts], []
        for i in range(m):
            b, c = new(), new()
            clause += [b, c]
            for x in pts:
                s.add_clause([-b, u[i][x]] if has[x - 1] else [-c, -d[i][x]])
            s.add_clause([-b] + [-u[i][p] for p in range(1, X.bit_length()) if not has[p - 1]])
            s.add_clause([-c] + [d[i][q] for q in range(mex(X) + 1, N + 1) if has[q - 1]])
        s.add_clause(clause)
    if not s.solve():
        return None
    M = s.get_model()
    return [tuple(''.join(str(p) for p in pts if M[v[i][p] - 1] > 0) or '-' for v in (u, d)) for i in range(m)]


def main():
    mode, N = sys.argv[1], int(sys.argv[2])
    if mode == 'nested':
        print(f'nested N={N}, {sys.argv[3]} labels (U_i, D_i):', nested(N, int(sys.argv[3])))
        return
    if mode == 'bare':
        S = Bare(N)
        at_most(S, N - 2)
        if S.s.solve():
            m = S.s.get_model()
            up, dn = ({X for X in S.out if m[V[X] - 1] > 0} for V in (S.U, S.D))
            print(f'bare N={N}: SAT, U {names(up)} D {names(dn)}, d = {len(functions(N, up | dn, (1 << N) - 1))}')
        else:
            print(f'bare N={N}: UNSAT')
        return
    if mode == 'cuts':
        for extreme in (True, False):
            t, S = time.time(), cut_system(N, extreme)
            r = S.s.solve()
            print(f'cuts N={N}', 'all cuts:' if extreme else 'without the two extreme cuts:', 'SAT' if r else 'UNSAT',
                  S.members() if r else '', f'{time.time() - t:.1f} s', flush=True)
        return
    seen, failed, total = Counter(), [], 0
    for up, dn in systems(N, int(sys.argv[3]), int(sys.argv[4]), S=clover_system(N) if mode == 'clover' else None):
        total += 1
        if mode == 'labels':
            r = labels(N, up, dn)
            seen[r] += 1
            if not r:
                failed.append(f'U {names(up)} D {names(dn)}')
        elif mode == 'blocks':
            found = list(blocks(N, up, dn))
            seen['systems with a block' if found else 'systems without'] += 1
            for p, q, c in found:
                F, low, upp = {x[0] for x in c}, acts_before(p, up, dn), acts_after(q, N, up, dn)
                seen['blocks'] += 1
                seen[f'  |F| - (q - p) = {len(F) - (q - p)}'] += 1
                seen['  some member acts before p and after q'] += bool(low & upp)
                seen['  some member of F acts before p or after q'] += bool(F & (low | upp))
        elif mode == 'gaps':
            d, bad = gaps(N, up, dn)
            seen[f'd = {d}, unsatisfiable gaps = {bad}'] += 1
            if bad < d:
                failed.append(f'd = {d}, gaps {bad}: U {names(up)} D {names(dn)}')
        elif mode == 'middle':
            found = list(middle(N, up, dn))
            for p, q, r, k in found:
                short = not any(p <= x[0] and x[1] <= q and x[:2] != (p, q) for x in found)
                name = 'shortest' if short else 'other'
                seen[f'{name}: surplus ' + (str(r) if r < 1 else '> 0')] += 1
                seen[f'{name}: with straddlers'] += k > 0
                if r < 0 or short and k:
                    text = f'{name} ({p}, {q}), surplus {r}, straddlers {k}: U {names(up)} D {names(dn)}'
                    failed.insert(0 if short else len(failed), text)
        else:
            d = len(functions(N, up | dn, (1 << N) - 1))
            r = '' if not d or mode == 'clover' else \
                whole(N, up, dn) if mode == 'whole' else f'greatest difference {deficiency(N, up | dn)}'
            seen[f'd = {d} {r}'.strip()] += 1
            if mode == 'clover' and d or mode == 'whole' and d and r != 'yes' or r.endswith('-1'):
                failed.append(f'd = {d} {r}: U {names(up)} D {names(dn)}')
    print(f'{mode} N={N}: {total} systems;', '; '.join(f'{k}: {seen[k]}' for k in sorted(seen, key=str)))
    for f in failed[:3]:
        print('   fails:', f)


if __name__ == '__main__':
    main()
