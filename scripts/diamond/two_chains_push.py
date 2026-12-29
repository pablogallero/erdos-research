#!/usr/bin/env python3
"""Tests for "Taking out any point" in notes/two-chains-split.md (session 275; needs python-sat).

Words as in notes/two-chains-system.md: a *system* on [N] is a pair (U, D). If t is not the mex of a member of U, then
    U' = traces W - t,      D' = T (t not in T)  and  (T + {1..t}) - t (t in T),   without the initial ones,
is a system on the other N - 1 points (Lean: `IsSystem.erase_push`). "Side U, point t" is this step; "side D, point t" is its
dual (t is not the max of a member of D). *Change* = number of new sets minus number of old sets, only counted; "with drop" =
the same after superfluous roles have been taken out of the new system (greedy).
Statement (S): every irredundant system has a step with change <= -1.  It would give |U u D| >= N - 1.

  families N COUNT      maximal families (all for n <= 5, COUNT random ones for n = 6..N), made irredundant in random order
  tight N SECONDS       systems on [N] with at most N - 1 sets, from the solver, for SECONDS seconds
  hard N SECONDS        the same, only systems in which the points 1, 2, N-1, N show no loss by the rules of two_chains_system.py.
                        "all found" = every irredundant one was seen
  points N SECONDS KIND which points give a loss, for KIND = tight or hard
Every step checks with brute force that the new pair is a system (`with drop` does it).
"""
import random
import sys
import time
from collections import Counter

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import two_chains_system as system  # noqa: E402
from two_chains_split import families, initial, inside, mex, mx, show  # noqa: E402
from two_chains_induction import Cadical153  # noqa: E402


def drop(X, t):
    low = X & (1 << (t - 1)) - 1
    return low | X >> t << (t - 1)


def push(U, D, t):
    low, b = (1 << (t - 1)) - 1, 1 << (t - 1)
    u, d = {drop(G, t) for G in U}, {drop(G | low if G & b else G, t) for G in D}
    return {G for G in u if not initial(G)}, {G for G in d if not initial(G)}


def dual(F, n):
    return {sum(1 << (n - 1 - i) for i in range(n) if not G >> i & 1) for G in F}


def irredundant(U, D, n, rng=None):
    out = [X for X in range(1 << n) if not initial(X)]
    B = {('u', G): [X for X in out if inside(X, G) and mex(G) < mx(X)] for G in U}
    B.update({('d', G): [X for X in out if inside(G, X) and mex(X) < mx(G)] for G in D})
    cnt = Counter(X for s in B.values() for X in s)
    assert all(cnt[X] for X in out), 'not a system'
    order = sorted(B, key=lambda k: len(B[k]))
    if rng:
        rng.shuffle(order)
    else:                               # first the sets that can go with all their roles
        for G in sorted(U | D, key=lambda G: sum(len(B.get((r, G), ())) for r in 'ud')):
            tot = Counter(X for r in 'ud' for X in B.get((r, G), ()))
            if all(cnt[X] > c for X, c in tot.items()):
                cnt.subtract(tot)
                B.pop(('u', G), None), B.pop(('d', G), None)
    for k in order:
        if k in B and all(cnt[X] > 1 for X in B[k]):
            cnt.subtract(B.pop(k))
    return {G for r, G in B if r == 'u'}, {G for r, G in B if r == 'd'}


def steps(U, D, n, reduce=True):
    """{(side, t): (change, change with drop, number of members cut in two)}"""
    res = {}
    for side, (P, Q) in (('U', (U, D)), ('D', (dual(D, n), dual(U, n)))):
        for t in range(1, n + 1):
            if any(mex(G) == t for G in P):
                continue
            u, d = push(P, Q, t)
            r = irredundant(u, d, n - 1) if reduce else (u, d)
            cut = sum(1 for G in P & Q if G >> (t - 1) & 1 and mex(G) < t and not initial(G | (1 << t) - 1))
            res[side, t if side == 'U' else n + 1 - t] = len(u | d) - len(U | D), len(r[0] | r[1]) - len(U | D), cut
    return res


def text(U, D):
    return ' | '.join(k + ' ' + ' '.join(map(show, sorted(F))) for k, F in (('both', U & D), ('only U', U - D), ('only D', D - U)))


def report(name, n, systems):
    t0, a, b, size, fail = time.time(), Counter(), Counter(), Counter(), []
    for U, D in systems:
        r = steps(U, D, n)
        c, e = (min(v[i] for v in r.values()) for i in (0, 1))
        a[c] += 1
        b[e] += 1
        size[len(U | D) - n + 1] += 1
        if c > -1:
            fail.append((e, text(U, D)))
    print(name, n, sum(a.values()), 'systems; sizes minus (N - 1):', dict(sorted(size.items())), '| least change:', dict(sorted(a.items())),
          '| with drop:', dict(sorted(b.items())), '| (S) fails:', fail[:1] or 'never', round(time.time() - t0, 1), 's', flush=True)


def solved(n, seconds, hard, rng):
    S, last, t0 = system.System(n, Cadical153()), [], time.time()
    if hard:
        system.ends(S)
    system.at_most(S, n - 1)
    while time.time() - t0 < seconds:
        avoid = [x for G in last if rng.random() < .35 for x in (-S.U[G], -S.D[G])]
        if S.s.solve(assumptions=avoid):
            m = {x for x in S.s.get_model() if x > 0}
            U, D = {X for X in S.out if S.U[X] in m}, {X for X in S.out if S.D[X] in m}
            S.s.add_clause([-S.U[X] for X in U] + [-S.D[X] for X in D])
            last = list(U | D)
            yield U, D
        elif avoid:
            last = []
        else:
            print('all found:', end=' ')
            return


def main(mode, n, k, kind='tight'):
    rng = random.Random(1)
    if mode == 'families':
        for m in range(4, n + 1):
            report(mode, m, (irredundant(set(F), set(F), m, rng) for F in list(families(m, 0 if m <= 5 else k, rng))))
    elif mode in ('tight', 'hard'):
        report(mode, n, solved(n, k, mode == 'hard', rng))
    else:
        st = Counter()
        for U, D in solved(n, k, kind == 'hard', rng):
            for (side, t), (c, _, cut) in steps(U, D, n, False).items():
                P, Q = (U, D) if side == 'U' else (dual(D, n), dual(U, n))
                s = t if side == 'U' else n + 1 - t
                st['some T with max t' if any(mx(G) == s for G in Q) else 'no T with max t', 'some W with mex t - 1' if any(mex(G) == s - 1 for G in P)
                   else 'no W with mex t - 1', 'cut' if cut else 'no cut', 'loss' if c < 0 else 'no loss'] += 1
        print('points', kind, n)
        for key, v in sorted(st.items()):
            print('   ', ', '.join(key) + ':', v, flush=True)


if __name__ == '__main__':
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), *sys.argv[4:])
