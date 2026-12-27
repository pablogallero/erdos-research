#!/usr/bin/env python3
"""Tests for the rank conjecture in notes/two-chains-rank.md (needs python-sat; imports two_chains_induction.py).

For a member G that is not an initial segment, g = mex G and weights b[u] > 0:
    w_G = sum over u in G, u > g, of b[u] (e_u - e_g).         Conjecture: the w_G of a maximal family have rank n - 1.
Equivalent (statement T): if lam is not constant and lam[g] is the b-average of lam over {u in G : u > g} for all G in a
family with (P), then some set X that is not balanced for lam is not linked to any member.
With weights c[g][u] that also depend on g the conjecture is FALSE for n = 6 (mode signs prints a counterexample).

  extremal N K SEED     families with N - 1 members from a solver (all of them if there are at most K): rank with
                        weights 1 and 31 other choices of b[u], some of them very uneven
  random N TRIALS SEED  the same for random maximal families
  all N                 every maximal family on [N] (N <= 6): rank with weights 1 and with one random choice of b[u]
  special               families (A), (B) of the induction note (n = 11), the 7-point family, the glued 15-point family
  statement N TRIALS SEED   statement T: random lam and b, random maximal choices among the balanced sets; does an
                        unlinked X exist, and is one of the form [x] - W, W = {m < x : lam_m <= t < mean of lam on (m, x]}
                        (or the mirror image)?
  signs N K SEED        families with N - 1 members (at most K): the determinant of the w_G as a polynomial in the weights;
                        do all coefficients have the same sign, for weights b[u] and for weights c[g][u]?
  area N TRIALS SEED    statement T for the self-dual version: G is balanced if the sum over v < u, v not in G, u in G, of
                        det(P_v, P_u) is 0, for vectors P_u = (b[u], b[u] lam[u]) in a half-plane
  priority N K SEED     is there an order of the points such that the edges {mex G, first point of G after mex G in this
                        order} connect [N]? K = 0: every maximal family (N <= 6); K > 0: K families with N - 1 members and
                        K random ones. "greedy": the order can be built point by point, see the note
  moves N K SEED        the same question by local search, for K families with N - 1 members: take a component of the graph
                        that does not contain 1 and move its least point to the front of the order. Component: a random
                        one (if 2000 moves are not enough: all orders), or always the one with the least least point
  universal N TRIALS SEED   lam without ties, generic means: is there one X that no "allowed" set at all is linked to?
  orders N TRIALS SEED  the same problem inside the down-sets of an order on [n] that is closed (i < j implies i' < j' for
                        i' <= i, j' >= j): least size of a maximal family by SAT for every such order, against the number
                        of incomparable pairs (i, i+1); and the rank for random maximal families
"""
import random
import sys
from collections import Counter
from itertools import combinations, permutations, product

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from two_chains_induction import CardEnc, EncType, Cadical153, Glucose4, Space, bits, initial, linked, mex, show  # noqa: E402

P = (1 << 61) - 1    # ranks are computed modulo this prime: a full rank there is a full rank over Q


def rank(M):
    M, rk = [[x % P for x in r] for r in M], 0
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        inv = pow(M[rk][c], P - 2, P)
        for i in range(rk + 1, len(M)):
            f = M[i][c] * inv % P
            if f:
                M[i] = [(a - f * b) % P for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def vectors(n, F, c):
    rows = []
    for G in F:
        g, w = mex(G) - 1, [0] * n
        for u in range(g + 1, n):
            if G >> u & 1:
                w[u] += c[g][u]
                w[g] -= c[g][u]
        rows.append(w)
    return rows


def weights(n):
    yield [[1] * n] * n
    yield [[2 ** u for u in range(n)]] * n
    yield [[2 ** (n - u) for u in range(n)]] * n
    yield [list(range(1, n + 1))] * n
    for _ in range(16):
        yield [[random.randint(1, 3) for _ in range(n)]] * n
    for _ in range(12):
        yield [[10 ** random.randint(0, 6) * random.randint(1, 9) for _ in range(n)]] * n


def ranks(n, F, st):
    st['families'] += 1
    for c in weights(n):
        st['rank computations'] += 1
        if rank(vectors(n, F, c)) < n - 1:
            st['RANK < n - 1'] += 1
            if st['RANK < n - 1'] < 4:
                print('deficient:', ' '.join(map(show, F)), c)


def least_families(n, k, st):
    """families with n - 1 members, at most k of them"""
    sp = Space(n)
    s = (Cadical153 if n < 8 else Glucose4)(bootstrap_with=sp.maximal() + CardEnc.atmost(
        lits=list(sp.var.values()), bound=n - 1, top_id=len(sp.out), encoding=EncType.seqcounter).clauses)
    for _ in range(k):
        if n >= 8:
            s.set_phases([x if random.random() < .1 else -x for x in sp.var.values()])
        if not s.solve():
            st['all such families seen'] = 1
            break
        m = s.get_model()
        F = [X for X in sp.out if m[sp.var[X] - 1] > 0]
        s.add_clause([-sp.var[X] for X in F])
        yield F


def extremal(n, k, seed):
    random.seed(seed)
    st = Counter()
    for F in least_families(n, k, st):
        ranks(n, F, st)
    print('extremal', n, dict(st), flush=True)


def det(M):
    M, s, last = [r[:] for r in M], 1, 1
    for k in range(len(M) - 1):
        if not M[k][k]:
            j = next((i for i in range(k + 1, len(M)) if M[i][k]), None)
            if j is None:
                return 0
            M[k], M[j], s = M[j], M[k], -s
        for i in range(k + 1, len(M)):
            for j in range(k + 1, len(M)):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // last
        last = M[k][k]
    return s * M[-1][-1]


def polynomial(n, F):
    """for each choice of a set U_g of |K_g| later points for each group K_g of members with the same mex g: the
    coefficient of the product of the weights c[g][u], u in U_g"""
    group, out = {}, {}
    for G in F:
        group.setdefault(mex(G) - 1, []).append(G)
    choices = []
    for g, K in sorted(group.items()):
        later = [u for u in range(g + 1, n) if any(G >> u & 1 for G in K)]
        minors = [(U, det([[G >> u & 1 for u in U] for G in K])) for U in combinations(later, len(K))]
        choices.append([(g, U, d) for U, d in minors if d])
    for ch in product(*choices):
        rows, coeff = [], 1
        for g, U, d in ch:
            coeff *= d
            rows += [[(i == u) - (i == g) for i in range(1, n)] for u in U]
        coeff *= det(rows)
        if coeff:
            out[tuple((g, U) for g, U, _ in ch)] = coeff
    return out


def signs(n, k, seed):
    random.seed(seed)
    st = Counter()
    for F in least_families(n, k, st):
        p, q = polynomial(n, F), Counter()
        for ch, v in p.items():
            q[tuple(sorted(u for _, U in ch for u in U))] += v
        st['families'] += 1
        st['zero for weights b[u]'] += not any(q.values())
        st['BOTH SIGNS for weights b[u]'] += len({v > 0 for v in q.values() if v}) == 2
        st['both signs for weights c[g][u]'] += len({v > 0 for v in p.values()}) == 2
    print('signs', n, dict(st), flush=True)
    if n == 6:
        F, c = [bits(map(int, w)) for w in '3 1245 246 12356 1456'.split()], [[1] * 6 for _ in range(6)]
        c[0][1], c[1][4], c[2][3], c[3][5] = 2, 4, 3, 4
        sp = Space(6)
        assert all((X in F) != any(Y in F for Y in sp.nb[X]) for X in sp.out)      # (P) and maximal
        print('3 1245 246 12356 1456 with c(1,2) = 2, c(2,5) = 4, c(3,4) = 3, c(4,6) = 4, the others 1: determinant',
              det([r[1:] for r in vectors(6, F, c)]), '; all weights 1:', det([r[1:] for r in vectors(6, F, [[1] * 6] * 6)]))


def area(n, trials, seed):
    random.seed(seed)
    sp, st = Space(n), Counter()
    for _ in range(trials):
        r = random.choice((1, 2, 3))
        Q = [(random.randint(1, 3), random.randint(-r, r)) for _ in range(n)]
        d = [[a * y - b * x for x, y in Q] for a, b in Q]
        if not any(map(any, d)):
            continue
        Z = [X for X in sp.out if sum(d[v][u] for u in range(n) if X >> u & 1 for v in range(u) if not X >> v & 1) == 0]
        zero = set(Z)
        for _ in range(4):
            random.shuffle(Z)
            bad = set()
            for X in Z:
                if X not in bad:
                    bad.update(sp.nb[X])
            st['families'] += 1
            st['NO UNLINKED X'] += not any(X not in bad and X not in zero for X in sp.out)
    print('area', n, dict(st), flush=True)


def randoms(n, trials, seed):
    random.seed(seed)
    sp, st = Space(n), Counter()
    for _ in range(trials):
        ranks(n, sp.random_family(), st)
    print('random', n, dict(st), flush=True)


def maximal_families(sp):
    """maximal independent sets of the graph "linked", by Bron-Kerbosch with pivots on the complement"""
    k = len(sp.out)
    ix = {X: i for i, X in enumerate(sp.out)}
    free = [(1 << k) - 1 - (1 << i) - sum(1 << ix[Y] for Y in sp.nb[X]) for i, X in enumerate(sp.out)]

    def members(m):
        while m:
            yield (m & -m).bit_length() - 1
            m &= m - 1

    def search(chosen, cand, done):
        if not cand and not done:
            yield [sp.out[i] for i in chosen]
            return
        pivot = max(members(cand | done), key=lambda i: (cand & free[i]).bit_count())
        for i in list(members(cand & ~free[pivot])):
            yield from search(chosen + [i], cand & free[i], done & free[i])
            cand &= ~(1 << i)
            done |= 1 << i
    yield from search([], (1 << k) - 1, 0)


def every(n):
    random.seed(1)
    sp, st = Space(n), Counter()
    tables = [[[1] * n] * n, [[random.randrange(1, 1000) for _ in range(n)]] * n]
    vec = [{X: vectors(n, [X], c)[0] for X in sp.out} for c in tables]
    for F in maximal_families(sp):
        st['families'] += 1
        for v in vec:
            st['RANK < n - 1'] += rank([v[X] for X in F]) < n - 1
    print('all', n, dict(st), flush=True)


def connects(n, stars, order):
    """order: the points except the first one, the most important first"""
    root = list(range(n))
    for g, U in stars:
        t = next(u for u in order if U >> u & 1)
        root = [root[t] if x == root[g] else x for x in root]
    return len(set(root)) == 1


def greedy(n, stars):
    """can C grow from one point to [n], if a member may be used when exactly one of these holds: mex G in C; a later
    point of G in C? In the first case one of its later points is added to C, in the second case mex G."""
    seen = {1 << q for q in range(n)}
    todo = list(seen)
    while todo:
        C = todo.pop()
        for g, U in stars:
            if (C >> g & 1) != (U & C != 0):
                for x in ([u for u in range(n) if U >> u & 1] if C >> g & 1 else [g]):
                    if C | 1 << x not in seen:
                        seen.add(C | 1 << x)
                        todo.append(C | 1 << x)
    return (1 << n) - 1 in seen


def moves(n, k, seed):
    random.seed(seed)
    st = Counter({'NO ORDER': 0})
    for F in least_families(n, k, st):
        stars = [(mex(G) - 1, G >> mex(G) << mex(G)) for G in F]
        st['families'] += 1
        for rule in ('random', 'least'):
            order, seen = list(range(n - 1, 0, -1)), set()
            for step in range(2000):
                root = list(range(n))
                for g, U in stars:
                    a, b = root[g], root[next(u for u in order if U >> u & 1)]
                    root = [min(a, b) if x in (a, b) else x for x in root]
                rest = sorted(set(root))[1:]
                if not rest or rule == 'least' and tuple(order) in seen:
                    break
                seen.add(tuple(order))
                x = rest[0] if rule == 'least' else random.choice(rest)
                order.remove(x)
                order.insert(0, x)
            if rest:
                good = sum(connects(n, stars, p) for p in permutations(range(1, n)))
                st['NO ORDER'] += not good
                st[rule + ' component: no end'] += 1
                print('  ', rule, 'component: no end;', good, 'good orders;', ' '.join(map(show, F)))
    print('moves', n, dict(st), flush=True)


def priority(n, k, seed):
    random.seed(seed)
    sp = Space(n)

    def randomly():
        for _ in range(k):
            w, b, bad, F = [random.uniform(-1, 1) for _ in range(n)], 3 * random.random(), set(), []
            for X in sorted(sp.out, key=lambda X: b * random.random() + sum(w[i] for i in range(n) if X >> i & 1)):
                if X not in bad:
                    F.append(X)
                    bad.update(sp.nb[X])
            yield F
    for name, source in (('least', least_families(n, k, Counter())), ('random', randomly())) if k else (
            ('every', maximal_families(sp)),):
        st = Counter({'NO ORDER': 0})
        for F in source:
            stars = [(mex(G) - 1, G >> mex(G) << mex(G)) for G in F]
            st['greedy' if greedy(n, stars) else 'another order' if any(
                connects(n, stars, p) for p in permutations(range(1, n))) else 'NO ORDER'] += 1
        print('priority', n, name, dict(st), flush=True)


FAMILY_A = '3 2.4.5.6 1.2.3.6.7 5.6.7 1.4.5.6.8 1.2.3.4.5.7.8 4.5.6.9 1.2.3.4.6.8.9 5.7.8.9 1.2.3.4.5.7.9.10 1.2.3.5.7.9.11 ' \
    '1.2.3.4.5.6.7.8.10.11 1.2.3.4.6.9.10.11 1.2.4.5.7.9.10.11 1.2.3.4.5.8.9.10.11 1.2.3.5.6.8.9.10.11 ' \
    '1.2.3.4.7.8.9.10.11 1.2.4.6.7.8.9.10.11'
FAMILY_B = '3 1.4 1.2.3.5 4.6 6.7 1.2.3.4.5.6.8 2.4.5.7.8 4.5.8.9 6.8.9 1.2.3.6.9.10 1.2.3.4.5.6.7.9.11 ' \
    '1.2.3.4.5.6.7.8.10.11 1.2.5.6.9.10.11 1.2.3.4.5.7.9.10.11 1.2.3.4.7.8.9.10.11 1.2.5.7.8.9.10.11'


def special():
    random.seed(1)
    F2 = [frozenset(map(int, w)) for w in '34 2356 12357 123467 13567 124567'.split()]
    F1 = [frozenset(8 - i for i in frozenset(range(1, 8)) - G) for G in F2]
    F15 = F1 + [{8}, set(range(1, 16)) - {8}] + [set(range(1, 9)) | {8 + i for i in G} for G in F2]
    for n, F in ((11, [bits(map(int, w.split('.'))) for w in FAMILY_A.split()]),
                 (11, [bits(map(int, w.split('.'))) for w in FAMILY_B.split()]),
                 (7, list(map(bits, F2))), (7, list(map(bits, F1))), (15, list(map(bits, F15)))):
        for name, H in (('family', F), ('dual', [sum(1 << (n - 1 - i) for i in range(n) if not G >> i & 1) for G in F])):
            st = Counter()
            assert not any(linked(a, b) for a in H for b in H)
            ranks(n, H, st)
            print(name, 'n =', n, 'members', len(H), dict(st), flush=True)


def value(X, lam, c):
    g = mex(X) - 1
    return sum(c[g][u] * (lam[u] - lam[g]) for u in range(g + 1, len(lam)) if X >> u & 1)


def candidates(n, lam, b):
    out = set()
    for x in range(2, n + 1):
        M = [sum(b[u] * lam[u] for u in range(m + 1, x)) / sum(b[m + 1:x]) for m in range(x - 1)]
        v = sorted(set(lam[:x]) | set(M))
        for t in v + [(p + q) / 2 for p, q in zip(v, v[1:])]:
            for W in ([m for m in range(x - 1) if lam[m] <= t < M[m] - 1e-9], [m for m in range(x - 1) if lam[m] >= t > M[m] + 1e-9]):
                if W:
                    out.add((1 << x) - 1 - sum(1 << m for m in W))
    return out


def statement(n, trials, seed):
    random.seed(seed)
    sp, st = Space(n), Counter()
    for t in range(trials):
        r = random.choice((1, 1, 2, 3))
        lam = [random.randint(-r, r) for _ in range(n)] if t % 3 else random.sample(range(n + 2), n)
        if len(set(lam)) == 1:
            continue
        b = [1] * n if t % 2 else [random.randint(1, 3) for _ in range(n)]
        Z = [X for X in sp.out if value(X, lam, [b] * n) == 0]
        zero, cand = set(Z), candidates(n, lam, b)
        for _ in range(4):
            random.shuffle(Z)
            bad = set()
            for X in Z:
                if X not in bad:
                    bad.update(sp.nb[X])
            st['families'] += 1
            st['NO UNLINKED X'] += not any(X not in bad and X not in zero for X in sp.out)
            st['no unlinked X of the form [x] - W'] += not any(X not in bad and X not in zero for X in cand)
    print('statement', n, dict(st), flush=True)


def universal(n, trials, seed):
    """allowed: values on both sides of lam_g, and not all u > g with lam_u >= M_g (if M_g > lam_g; mirrored if <)."""
    random.seed(seed)
    sp, st = Space(n), Counter()
    for _ in range(trials):
        lam = random.sample(range(n), n)
        b = [random.choice((.1, .3, 1, 1, 2, 5)) * random.random() for _ in range(n)]
        M = [sum(b[u] * lam[u] for u in range(m + 1, n)) / sum(b[m + 1:]) for m in range(n - 1)]

        def allowed(X):
            g = mex(X) - 1
            S, s = [u for u in range(g + 1, n) if X >> u & 1], 1 if M[g] > lam[g] else -1
            return min(lam[u] for u in S) < lam[g] < max(lam[u] for u in S) and any(
                s * (lam[u] - M[g]) >= 0 and u not in S for u in range(g + 1, n))
        ok = {X for X in sp.out if allowed(X)}
        U = [X for X in sp.out if X not in ok and not any(Y in ok for Y in sp.nb[X])]
        st['orders'] += 1
        st['NO UNIVERSAL X'] += not U
        st['none of the form [m-1] + {m+1}'] += not any(
            X == ((1 << m) - 1 | 1 << (m + 1)) for X in U for m in range(n - 1))
        st['no universal level set of a prefix'] += not any(
            X == sum(1 << u for u in range(x) if s * lam[u] > s * t) for X in U for x in (X.bit_length(),) for t in range(-1, n + 1) for s in (1, -1))
    print('universal', n, dict(st), flush=True)


def closed_orders(n):
    """tuples h: i and j > i are incomparable exactly if j <= h[i]"""
    def rec(h):
        if len(h) == n:
            yield tuple(h)
            return
        for v in range(max(len(h) + 1, h[-1] if h else 1), n + 1):
            yield from rec(h + [v])
    yield from rec([])


def orders(n, trials, seed):
    random.seed(seed)
    st, full = Counter(), []
    for h in closed_orders(n):
        below = [sum(1 << i for i in range(j) if h[i] < j + 1) for j in range(n)]
        out = [X for X in range(1 << n) if not initial(X) and all(below[i] & ~X == 0 for i in range(n) if X >> i & 1)]
        nb = {X: [Y for Y in out if linked(X, Y)] for X in out}
        v = {X: i + 1 for i, X in enumerate(out)}
        cl = [[v[X]] + [v[Y] for Y in nb[X]] for X in out] + [[-v[X], -v[Y]] for X in out for Y in nb[X] if X < Y]
        pairs = sum(h[i] > i + 1 for i in range(n - 1))
        size = [bool(Cadical153(bootstrap_with=cl + CardEnc.atmost(lits=list(v.values()), bound=b, top_id=len(out),
                encoding=EncType.seqcounter).clauses).solve()) for b in (pairs - 1, pairs) if b >= 0] if out else [False, True]
        st['orders'] += 1
        st['LEAST SIZE IS NOT THE NUMBER OF PAIRS'] += size[-1] is not True or size[0] is not (len(size) == 1)
        if pairs == n - 1:
            full.append((out, nb))
    for _ in range(trials):
        out, nb = random.choice(full)
        w, k = [random.uniform(-1, 1) for _ in range(n)], 3 * random.random()
        bad, F = set(), []
        for X in sorted(out, key=lambda X: k * random.random() + sum(w[i] for i in range(n) if X >> i & 1)):
            if X not in bad:
                F.append(X)
                bad.update(nb[X])
        ranks(n, F, st)
    print('orders', n, dict(st), flush=True)


if __name__ == '__main__':
    cmd, args = sys.argv[1], list(map(int, sys.argv[2:]))
    {'all': every, 'signs': signs, 'area': area, 'priority': priority, 'moves': moves, 'extremal': extremal,
     'random': randoms, 'special': special, 'statement': statement, 'universal': universal, 'orders': orders}[cmd](*args)
