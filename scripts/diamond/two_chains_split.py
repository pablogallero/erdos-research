#!/usr/bin/env python3
"""Tests for notes/two-chains-split.md (session 275; needs python-sat, imports two_chains_induction.py).

Words as in notes/two-chains-system.md. A *family* is a set of non-initial subsets of [N] with (1): G inside H, G != H
implies max G < mex H; every member has both roles. A *system* has separate roles. X is *blocked* by U if X is inside U and
mex U < max X, by D if D is inside X and mex X < max D. The graph H has the points 1..N and an edge {mex G, max G} for each
member. A point v is *mixed* if some member has mex = v and some member has max = v + 1.

  border N       is there a system with n - 2 sets that blocks every X without n or with 1?  For n = 3..N.
  short N        the same for all X with max X - mex X <= L: the least L that excludes n - 2 sets
  twotrees N     is there a family whose graph H is exactly two trees, on S and on T, and that blocks every X comparable with
                 S or with T?  For every S, n = 4..N; also without (1)
  component N    is there a family with at most n - 2 members that blocks every X comparable with a union of components of H?
  split N COUNT  maximal families (all for n <= 6, COUNT random ones for n = 7..N): the largest number of points that one
                 point z gives to the members, compared with n - 1
  unmixed N      least size of a maximal family without mixed points; and: a maximal family without mixed points such that
                 for every z some point is not given (any size)
  lonely N       lonely members G = (a, w) (nobody else has the same mex or the same max): is there one with p not mixed?
                 Two with the same p?  (p = least v >= a such that some member has max = v + 1; q = greatest mex <= w)
  clash N        lonely G, H with p(G) = q(H) mixed, q(G) and p(H) not mixed?
  neverend N     families in which x is neither a mex nor a max: is there one with at most n - 2 members? Which points does x
                 not always give? Is there one with at most x - 2 members that give points < x, and of which least size?
  homology N COUNT  the sets W_G of chains that meet a set blocked by G, for families with at most n - 1 members: reduced
                 homology (mod 2) of the intersection of all W_G, and of its part near the initial segments, in the degree
                 that counts for the Mayer-Vietoris argument of the note
"""
import random
import sys
import time
from collections import Counter

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from two_chains_induction import CardEnc, EncType, Cadical153, Space, initial, mex, show  # noqa: E402


def inside(X, Y):
    return X & ~Y == 0


def bit(X, p):
    return X >> (p - 1) & 1


def mx(X):
    return X.bit_length()


def above(X, out):
    return [W for W in out if inside(X, W) and mex(W) < mx(X)]


def below(X, out):
    return [T for T in out if inside(T, X) and mex(X) < mx(T)]


def noninitial(N):
    return [X for X in range(1 << N) if not initial(X)]


def at_most(s, lits, bound, top):
    if bound == 0:
        for x in lits:
            s.add_clause([-x])
    elif len(lits) > bound:
        c = CardEnc.atmost(lits=lits, bound=bound, top_id=top, encoding=EncType.seqcounter)
        for q in c.clauses:
            s.add_clause(q)
        return max(top, c.nv)
    return top


def least_system(N, count, test):
    """a system (roles apart) with at most `count` sets that blocks every X with test(X), or None"""
    out = noninitial(N)
    U = {X: 3 * i + 1 for i, X in enumerate(out)}
    D = {X: 3 * i + 2 for i, X in enumerate(out)}
    M = {X: 3 * i + 3 for i, X in enumerate(out)}
    s = Cadical153()
    for X in out:
        s.add_clause([-U[X], M[X]])
        s.add_clause([-D[X], M[X]])
        for Y in out:
            if X != Y and inside(X, Y) and mx(X) >= mex(Y):
                s.add_clause([-D[X], -U[Y]])
        if test(X):
            s.add_clause([U[W] for W in above(X, out)] + [D[T] for T in below(X, out)])
    at_most(s, list(M.values()), count, 3 * len(out))
    r = None
    if s.solve():
        m = {x for x in s.get_model() if x > 0}
        r = ' '.join(show(X) + '/' + 'u' * (U[X] in m) + 'd' * (D[X] in m) for X in out if U[X] in m or D[X] in m)
    s.delete()
    return r


def border(N):
    for n in range(3, N + 1):
        r = least_system(n, n - 2, lambda X: bit(X, 1) or not bit(X, n))
        print('border', n, 'system with n - 2 sets:', r or 'none (UNSAT)', flush=True)


def short(N):
    for n in range(3, N + 1):
        for L in range(1, n):
            r = least_system(n, n - 2, lambda X: mx(X) - mex(X) <= L)
            if r is None:
                break
            last = r
        print('short', n, 'least L that excludes n - 2 sets:', L, '| for L - 1:', last if L > 1 else '-', flush=True)


def family_solver(N, rule1=True):
    out = noninitial(N)
    M = {X: i + 1 for i, X in enumerate(out)}
    s = Cadical153()
    if rule1:
        for X in out:
            for Y in out:
                if X != Y and inside(X, Y) and mx(X) >= mex(Y):
                    s.add_clause([-M[X], -M[Y]])
    return out, M, s


def twotrees(N):
    for rule1 in (True, False):
        for n in range(4, N + 1):
            t, bad, full = time.time(), [], (1 << n) - 1
            for S in range(1, full, 2):
                T = full & ~S
                out, M, s = family_solver(n, rule1)
                top = len(out)
                for G in out:
                    if bit(S, mex(G)) != bit(S, mx(G)):
                        s.add_clause([-M[G]])
                for X in out:
                    if any(inside(X, R) or inside(R, X) for R in (S, T)):
                        s.add_clause([M[G] for G in above(X, out) + below(X, out)])
                for R in (S, T):
                    pts = [v for v in range(1, n + 1) if bit(R, v)]
                    top = at_most(s, [M[G] for G in out if bit(R, mex(G)) and bit(R, mx(G))], len(pts) - 1, top)
                    for m in range(1, 1 << (len(pts) - 1)):         # every cut of R is crossed: connected
                        P = {v for i, v in enumerate(pts) if m >> i & 1}
                        s.add_clause([M[G] for G in out if mex(G) in pts and (mex(G) in P) != (mx(G) in P)])
                if s.solve():
                    m = {x for x in s.get_model() if x > 0}
                    bad.append(show(S) + ': ' + ' '.join(show(G) for G in out if M[G] in m))
                s.delete()
            print('twotrees', n, 'with (1)' if rule1 else 'without (1)', (1 << (n - 1)) - 1, 'splits, families found:',
                  len(bad), bad[:1], round(time.time() - t, 1), 's', flush=True)
        N = min(N, 7)


def component(N):
    for n in range(4, N + 1):
        t, full = time.time(), (1 << n) - 1
        out, M, s = family_solver(n)
        block = {X: [M[G] for G in above(X, out) + below(X, out)] for X in out}
        for S in range(1, full, 2):
            cross = [M[G] for G in out if bit(S, mex(G)) != bit(S, mx(G))]
            for X in out:
                if any(inside(X, R) or inside(R, X) for R in (S, full & ~S)):
                    s.add_clause(list(set(block[X] + cross)))
        at_most(s, list(M.values()), n - 2, len(out))
        r = s.solve()
        m = {x for x in s.get_model() if x > 0} if r else ()
        print('component', n, 'family with at most n - 2 members:',
              ' '.join(show(G) for G in out if M[G] in m) if r else 'none (UNSAT)', round(time.time() - t, 1), 's', flush=True)


def given(G, z):
    """the point that z gives to G, as in `le_card_of_split` in ErdosResearch/TwoChainsSplit.lean: mex G or max G - 1"""
    a, b = mex(G), mx(G)
    return a if a > z or a < z <= b and bit(G, z) else b - 1


def families(n, count, rng):
    sp = Space(n)
    s, c = Cadical153(bootstrap_with=sp.maximal()), 0
    while not count or c < count:
        if not s.solve(assumptions=[sp.var[X] for X in rng.sample(sp.out, rng.randrange(4))] if count else []):
            if count:
                continue
            return
        m = s.get_model()
        F = [X for X in sp.out if m[sp.var[X] - 1] > 0]
        s.add_clause([-sp.var[X] for X in F])
        c += 1
        yield F


def split(N, count):
    rng = random.Random(1)
    for n in range(3, N + 1):
        st, ex = Counter(), []
        for F in families(n, 0 if n <= 6 else count, rng):
            d = max(len({given(G, z) for G in F}) for z in range(1, n + 1)) - (n - 1)
            st[d] += 1
            if d:
                ex.append(F)
        print('split', n, 'best z against n - 1:', dict(st), 'smallest exception:',
              ' '.join(map(show, min(ex, key=len))) if ex else '-', flush=True)


def marked(n):
    """solver for maximal families, with variables: mex at v (A), max at v + 1 (B), at most one there, member with ends"""
    sp = Space(n)
    s, top, A, B, one, E = Cadical153(bootstrap_with=sp.maximal()), len(sp.out), {}, {}, {}, {}
    for v in range(1, n):
        for name, T, f in (('A', A, mex), ('B', B, lambda G: mx(G) - 1)):
            lits = [sp.var[G] for G in sp.out if f(G) == v]
            top += 1
            T[v] = top
            s.add_clause([-top] + lits)
            for x in lits:
                s.add_clause([T[v], -x])
            top += 1
            e = one[name, v] = top
            prev = None
            for x in lits:
                top += 1
                s.add_clause([-e, -x, top])
                if prev:
                    s.add_clause([-e, -prev, top])
                    s.add_clause([-e, -prev, -x])
                prev = top
    for a in range(1, n):
        for w in range(a + 1, n):
            top += 1
            E[a, w] = top
            s.add_clause([-top] + [sp.var[G] for G in sp.out if mex(G) == a and mx(G) == w + 1])
    return sp, s, top, A, B, (lambda a, w: [E[a, w], one['A', a], one['B', w]])


def members(sp, s):
    m = {x for x in s.get_model() if x > 0}
    return ' '.join(show(G) for G in sp.out if sp.var[G] in m)


def unmixed(N):
    for n in range(5, N + 1):
        sp, s, top, A, B, _ = marked(n)
        for v in A:
            s.add_clause([-A[v], -B[v]])
        for size in range(n - 2, 3 * n):
            s.delete()
            sp, s, top, A, B, _ = marked(n)
            for v in A:
                s.add_clause([-A[v], -B[v]])
            at_most(s, list(sp.var.values()), size, top)
            if s.solve():
                break
        least = members(sp, s)
        s.delete()
        sp, s2, top, A, B, _ = marked(n)
        for v in A:
            s2.add_clause([-A[v], -B[v]])
        for z in range(1, n + 1):
            c = []
            for v in range(1, n):
                top += 1
                c.append(top)
                for G in sp.out:
                    if v == given(G, z):
                        s2.add_clause([-top, -sp.var[G]])
            s2.add_clause(c)
        r = members(sp, s2) if s2.solve() else 'none (UNSAT)'
        s2.delete()
        print('unmixed', n, 'least size', size, least, '| no z gives all points:', r, flush=True)


def lonely(N):
    for n in range(5, N + 1):
        sp, s, top, A, B, ends = marked(n)
        single, shared = [], []
        for a in range(1, n):
            for w in range(a + 1, n):
                for p in range(a + 1, w + 1):
                    if s.solve(assumptions=ends(a, w) + [B[p], -A[p]] + [-B[v] for v in range(a, p)]):
                        single.append(((a, w), p, members(sp, s)))
                for a1 in range(1, n):
                    for w1 in range(a1 + 1, w):
                        for p in range(max(a, a1), w1 + 1):
                            if a1 != a and s.solve(assumptions=ends(a, w) + ends(a1, w1) + [B[p]] +
                                                   [-B[v] for v in range(min(a, a1), p)]):
                                shared.append(((a, w), (a1, w1), p, members(sp, s)))
        s.delete()
        print('lonely', n, 'with p not mixed:', len(single), single[:1], '| two with the same p:', len(shared), shared[:1], flush=True)


def clash(N):
    for n in range(6, N + 1):
        t, c, found = time.time(), 0, []
        sp, s, top, A, B, ends = marked(n)
        R = range
        for a1, h, a, P, w1, g, w in ((a1, h, a, P, w1, g, w) for a1 in R(1, n) for h in R(a1 + 1, n) for a in R(h + 1, n)
                                      for P in R(a, n) for w1 in R(P, n) for g in R(w1 + 1, n) for w in R(g + 1, n)):
            c += 1
            if s.solve(assumptions=ends(a, w) + ends(a1, w1) + [A[P], B[P], B[h], -A[h], A[g], -B[g]] +
                       [-B[v] for v in [*R(a1, h), *R(a, P)]] + [-A[v] for v in [*R(P + 1, w1 + 1), *R(g + 1, w + 1)]]):
                found.append(((a, w), (a1, w1), P, h, g, members(sp, s)))
        s.delete()
        print('clash', n, 'positions', c, 'found', len(found), found[:1], round(time.time() - t, 1), 's', flush=True)


def rank2(rows):
    piv = {}
    for v in rows:
        while v:
            h = v.bit_length()
            if h not in piv:
                piv[h] = v
                break
            v ^= piv[h]
    return len(piv)


def homology(N, count):
    rng = random.Random(1)
    for n in range(4, N + 1):
        full, chains = (1 << n) - 1, {0: [()]}
        for k in range(1, n):
            chains[k] = [c + (X,) for c in chains[k - 1] for X in range(1, full) if not c or X != c[-1] and inside(c[-1], X)]
        out = [X for X in noninitial(n)]
        near = {(1 << k) - 1 for k in range(1, n)}
        st, ex = Counter(), {}
        for _ in range(count):
            size, F = rng.randrange(1, n), []
            for G in rng.sample(out, len(out)):
                if len(F) < size and all(not (inside(G, H) and mx(G) >= mex(H) or inside(H, G) and mx(H) >= mex(G)) for H in F):
                    F.append(G)
            sets = [{X for X in out if inside(X, G) and mex(G) < mx(X) or inside(G, X) and mex(X) < mx(G)} for G in F]
            for name, P in (('all', sets), ('near', sets + [near])):
                t = len(P)
                if t > n - 1 or name == 'all' and t > n - 2:
                    continue
                # dual: the chains that miss some P; reduced cohomology in degree t - 2
                K = [[c for c in chains.get(k, []) if not all(any(X in Q for X in c) for Q in P)] for k in (t - 2, t - 1, t)] \
                    if t >= 2 else [[], [()], [c for c in chains[1] if not all(any(X in Q for X in c) for Q in P)]]

                def rk(lo, hi):
                    ix = {c: i for i, c in enumerate(lo)}
                    return rank2([sum(1 << ix[c[:i] + c[i + 1:]] for i in range(len(c))) for c in hi]) if lo and hi else 0
                b = len(K[1]) - rk(K[0], K[1]) - rk(K[1], K[2])
                st[name, len(F), b] += 1
                if b:
                    ex.setdefault((name, len(F)), ' '.join(map(show, F)))
        print('homology', n, {f'{k[0]}, {k[1]} members, rank {k[2]}': st[k] for k in sorted(st)}, 'first with rank > 0:', ex, flush=True)


def neverend(N):
    def run(n, x, size=None, low=None, missing=None):
        sp, s, top, A, B, _ = marked(n)
        s.add_clause([-A[x]])
        s.add_clause([-B[x - 1]])
        if missing:
            for G in sp.out:
                if given(G, x) == missing:
                    s.add_clause([-sp.var[G]])
        if low is not None:
            top = at_most(s, [sp.var[G] for G in sp.out if given(G, x) < x], low, top) or top
        if size is not None:
            at_most(s, list(sp.var.values()), size, top)
        r = members(sp, s) if s.solve() else None
        s.delete()
        return r
    for n in range(5, N + 1):
        for x in range(3, n - 1):
            t = time.time()
            few = run(n, x, size=n - 2)
            miss = [v for v in range(1, n) if run(n, x, missing=v)]
            short_side = run(n, x, low=x - 2)
            size = short_side and next(k for k in range(n - 1, 4 * n) if run(n, x, size=k, low=x - 2))
            print('neverend', n, 'x =', x, '| at most n - 2 members:', few or 'none (UNSAT)', '| can be missing:', miss,
                  '| at most x - 2 low members:', f'least size {size}, e.g. {short_side}' if size else 'none (UNSAT)',
                  round(time.time() - t, 1), 's', flush=True)


if __name__ == '__main__':
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    globals()[sys.argv[1]](*map(int, sys.argv[2:]))
