#!/usr/bin/env python3
"""Tests for the bound in notes/two-chains-bound.md (needs python-sat; imports two_chains_induction.py).

F: the members of a maximal family with (P) on [n] that are not initial segments. Member G is the edge {mex G, max G - 1} of a
graph on the vertices 1, ..., n - 1. A *single* is a component with two vertices and one edge; K = their number, g = number of
the other vertices. check() tests every step of the proof on one family, straight from the definitions, and fails loudly.

  all N              every maximal family (N <= 6)
  random N K SEED    K random maximal families
  many N K COUNT     families with at least K singles, from a solver (random families almost never have one)
  kmax N             the largest number of singles (SAT, all maximal families), with one family
  twins N K [BOUND]  is there a maximal family (with <= BOUND members) and K points that no member separates?
  hall N WIDE        do the vertices always have different members G_v? v in [mex, max - 1] if WIDE = 1, else v in
                     [mex, first ascent] or [last ascent, max - 1] (SAT for each set of vertices: Hall's condition)
"""
import random
import sys
import time
from collections import Counter

sys.dont_write_bytecode = True
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from two_chains_induction import CardEnc, EncType, Cadical153, Glucose4, Space, mex  # noqa: E402


def top(X):
    return X.bit_length()


def words(F):
    return ' '.join('.'.join(str(i + 1) for i in range(top(X)) if X >> i & 1) for X in F)


def check(F, n, st):
    """every step of the proof; st collects what was seen"""
    touch = {v: [G for G in F if v in (mex(G), top(G) - 1)] for v in range(1, n)}
    assert all(touch.values()), ('isolated vertex', words(F))
    S = [G for G in F if mex(G) != top(G) - 1 and touch[mex(G)] == touch[top(G) - 1] == [G]]
    K, g = len(S), n - 1 - 2 * len(S)
    end = {mex(G): ('L', G) for G in S} | {top(G) - 1: ('R', G) for G in S}

    def low(v, a):       # v is max - 1 of a member with smaller mex (the vertex n does not exist)
        return v == n or any(top(J) - 1 == v and mex(J) < a for J in F)

    def far(v, u):       # v is the mex of a member that reaches further (the vertex 0 does not exist)
        return v == 0 or any(mex(H) == v and top(H) > u for H in F)
    near = {G for G in S if low(top(G) - 2, mex(G)) and low(top(G), mex(G))}
    out = {G for G in S if far(mex(G) - 1, top(G)) and far(mex(G) + 1, top(G))}
    for G in S:
        a, u = mex(G), top(G)
        assert G >> a & 1 and not G >> u - 2 & 1 and G in near | out, ('alternative', words(F), words([G]))
        if G in near:        # the neighbours of the right end are good or right ends of singles that are not near
            assert all(end[v][0] == 'R' and end[v][1] not in near for v in (u - 2, u) if v in end), ('near', words(F))
        if G in out:
            assert all(end[v][0] == 'L' and end[v][1] not in out for v in (a - 1, a + 1) if v in end), ('far', words(F))
    for v in range(2, n - 1):
        three = [end.get(w) for w in (v - 1, v, v + 1)]
        if None not in three and len({k for k, _ in three}) == 1:
            st['three in a row'] += 1
            good = near if three[0][0] == 'L' else out
            assert three[0][1] in good or three[2][1] in good, ('two', words(F))
    q, p = K - len(near), K - len(out)
    assert K <= 2 * min(p, q) + g and 2 * q <= p + 2 * g + 1 and 2 * p <= q + 2 * g + 1, ('count', words(F))
    assert K <= 5 * g + 2 and 3 * len(F) + K >= 2 * (n - 1) and 33 * len(F) + 19 >= 17 * n, ('bound', words(F))
    st['families'] += 1
    st['singles', K] += 1
    st['least g - K'] = min(st.get('least g - K', n), g - K)


def singles_solver(n):
    """maximal families; k[a, b] implies that {a, b} is a component with one edge"""
    sp = Space(n)
    s, v, number = Cadical153(bootstrap_with=sp.maximal()), sp.var, len(sp.var)
    k = {}
    for a in range(1, n - 1):
        for b in range(a + 1, n):
            number += 1
            k[a, b] = sel = number
            same = []
            for X in sp.out:
                e = mex(X), top(X) - 1
                if e == (a, b):
                    same.append(v[X])
                elif a in e or b in e:
                    s.add_clause([-sel, -v[X]])
            card = CardEnc.atmost(lits=same, bound=1, top_id=number, encoding=EncType.seqcounter)
            number = max(number, card.nv)
            for c in card.clauses:
                s.add_clause(c + [-sel])
    return sp, s, k, number


def at_least(s, k, number, K):
    card = CardEnc.atleast(lits=list(k.values()), bound=K, top_id=number, encoding=EncType.seqcounter)
    for c in card.clauses:
        s.add_clause(c)
    return max(number, card.nv)


def model(sp, s):
    m = s.get_model()
    return [X for X in sp.out if m[sp.var[X] - 1] > 0]


def twins(n, k, bound=None):
    """a set C of >= k points such that every member contains C or is disjoint from C"""
    sp = Space(n)
    s, v = Cadical153(bootstrap_with=sp.maximal()), sp.var
    number = max(v.values())
    C = [number + i for i in range(1, n + 1)]
    number += n
    for X in sp.out:
        number += 1          # true: X contains C, false: X is disjoint from C
        for i in range(n):
            s.add_clause([-v[X], -C[i], number if X >> i & 1 else -number])
    cards = [CardEnc.atleast(lits=C, bound=k, top_id=number, encoding=EncType.seqcounter)]
    if bound is not None:
        cards.append(CardEnc.atmost(lits=list(v.values()), bound=bound, top_id=max(number, cards[0].nv), encoding=EncType.seqcounter))
    for c in cards:
        for cl in c.clauses:
            s.add_clause(cl)
    if not s.solve():
        return None
    true = {x for x in s.get_model() if x > 0}
    F, c = [X for X in sp.out if v[X] in true], sum(1 << i for i in range(n) if C[i] in true)
    assert c.bit_count() >= k and all(X & c in (0, c) for X in F)
    check(F, n, Counter())
    return f'class {words([c])} members {len(F)}: {words(F)}'


def hall(n, wide):
    def vertices(G):
        asc = [v for v in range(1, n) if not G >> v - 1 & 1 and G >> v & 1]
        return {v for v in range(mex(G), top(G)) if wide or v <= asc[0] or v >= asc[-1]}
    sp = Space(n)
    base, own = sp.maximal(), {X: sum(1 << v for v in vertices(X)) for X in sp.out}
    todo = [V for V in range(2, 1 << n, 2) if V <= sum(1 << n - v for v in range(1, n) if V >> v & 1)]   # up to reversal
    for V in sorted(todo, key=int.bit_count):
        s = Cadical153(bootstrap_with=base)
        for cl in CardEnc.atmost(lits=[sp.var[X] for X in sp.out if own[X] & V], bound=V.bit_count() - 1,
                                 top_id=len(sp.var), encoding=EncType.seqcounter).clauses:
            s.add_clause(cl)
        if s.solve():
            F = model(sp, s)
            check(F, n, Counter())
            return f'FALSE for the vertices {[v for v in range(1, n) if V >> v & 1]}: {words(F)}'
        s.delete()
    return f'true for all maximal families ({len(todo)} sets of vertices up to reversal)'


def main(mode, n, *args):
    if mode in ('twins', 'hall'):
        t0 = time.time()
        print(mode, n, *args, '->', {'twins': twins, 'hall': hall}[mode](n, *args), f'({time.time() - t0:.0f} s)', flush=True)
        return
    st, t0 = Counter(), time.time()
    if mode == 'all':
        sp = Space(n)
        s = Glucose4(bootstrap_with=sp.maximal())
        while s.solve():
            F = model(sp, s)
            check(F, n, st)
            s.add_clause([-sp.var[X] for X in F])
    elif mode == 'random':
        random.seed(args[1])
        sp = Space(n)
        for _ in range(args[0]):
            check(sp.random_family(), n, st)
    elif mode == 'many':
        sp, s, k, number = singles_solver(n)
        at_least(s, k, number, args[0])
        while st['families'] < args[1] and s.solve():
            F = model(sp, s)
            chosen = [e for e in k if s.get_model()[k[e] - 1] > 0]
            check(F, n, st)
            # another family; every fifth time also other places for the singles
            s.add_clause([-sp.var[X] for X in F] if st['families'] % 5 else [-k[e] for e in chosen])
    elif mode == 'kmax':
        sp, s, k, number = singles_solver(n)
        K, last = 0, None
        while True:
            number = at_least(s, k, number, K + 1)
            if not s.solve():
                break
            K, last = K + 1, model(sp, s)
            check(last, n, st)
        print('kmax', n, 'largest number of singles', K, *(['e.g.', words(last)] if last else []), end=' ')
    print(mode, n, *args, dict(st), f'{time.time() - t0:.0f} s', flush=True)


if __name__ == '__main__':
    main(sys.argv[1], *map(int, sys.argv[2:]))
