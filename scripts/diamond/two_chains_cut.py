#!/usr/bin/env python3
"""Tests for the cut conjecture in notes/two-chains-cut.md (needs python-sat; imports two_chains_rank.py).

F: a maximal family with (P) on [n], without the initial segments [k]. Cut [n] after the point c. A member G crosses if
mex G <= c < max G. Above the cut the members T with [c] in T give the sets T - [c]; the crossing members give G - [c], and
these are only needed for sets that contain them. up(F, c) enlarges them as in the note until all sets on (c, n] form a
maximal family with (P), and returns the new ones that are left. Below the cut: the same for the dual family.
    e(c) = #crossing - 1 - #new below - #new above.        Conjecture (cut): e(c) >= 0 for some c,
where #new is the LEAST possible number of new sets. up() gives an upper bound for it. Only if this bound shows no good cut
(also with 30 other orders of the steps), exact_gains() finds the least numbers with a solver: "procedure not enough".

  all N                 every maximal family (N <= 6); for N <= 5, and for a sample for N = 6, the completed families are
                        checked to be maximal with (P) from the definitions
  least N K SEED        at most K families with N - 1 members, from a solver
  random N K SEED       random maximal families
  descent N SECONDS SEED   exchange members to make max e(c), then the number of good cuts, as small as possible
  last N M SECONDS SEED exchange members to make e(N - M) as small as possible: "Three points" (M = 3) says never below -1.
                        SECONDS = 0: every maximal family instead (N <= 6). "least" counts are with least completions
  noloss N K SEED top|ends   families without a loss at the points above q (top) or at both ends (ends, N >= 11), from the
                        solver formula in two_chains_induction.py; these killed our earlier conjectures
  special               families (A), (B) (n = 11), the 7-point family, the glued 15-point family of the induction note
  cuts N K              for every set C of K cuts: is there a maximal family where fewer than K members cross a cut of C?
                        (SAT, all maximal families; "bad" counts the sets C with such a family)
  partitions N          the same for every partition of [N] in k classes: fewer than k - 1 members G for which
                        {mex G} and the later points of G meet two classes?
"""
import random
import sys
import time
from collections import Counter
from itertools import combinations

sys.dont_write_bytecode = True
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import two_chains_rank as R  # noqa: E402
from two_chains_induction import CardEnc, EncType, Cadical153, Glucose4, Space, noloss_clauses  # noqa: E402


def gap(X):
    """first missing point, counted from 0"""
    return (~X & (X + 1)).bit_length() - 1


def top(X):
    return X.bit_length() - 1


def initial(X):
    return X & (X + 1) == 0


def linked(T, W):
    """T strictly inside W, and max T > mex W"""
    return T != W and T & ~W == 0 and gap(W) < top(T)


def dual(X, n):
    return int(format((1 << n) - 1 & ~X, f'0{n}b')[::-1], 2)


def up(F, c, rng=None):
    """(old sets, new sets) above the cut, moved down by c"""
    old = [G >> c for G in F if gap(G) >= c]
    new = [G >> c for G in F if gap(G) < c <= top(G)]
    if rng:
        rng.shuffle(new)

    def close(K):
        while True:
            H = next((H for H in old if linked(H, K)), None)
            if H is None:
                return K
            K |= (2 << top(H)) - 1

    def clean(sets):
        return list(dict.fromkeys(K for K in sets if not initial(K)))
    new = clean(map(close, new))
    while True:
        pair = next(((K, j) for K in new for j, L in enumerate(new) if linked(K, L)), None)
        if pair is None:
            return old, new
        K, j = pair
        new[j] = close(new[j] | (2 << top(K)) - 1)
        new = clean(new)


def cut_data(F, n, tries=1, rng=None):
    """[(crossing, new below, new above) for c = 1, ..., n - 1]; the order of the steps can matter: least of `tries`"""
    D = [dual(G, n) for G in F]
    return [(sum(gap(G) < c <= top(G) for G in F),
             min(len(up(D, n - c, rng if t else None)[1]) for t in range(tries)),
             min(len(up(F, c, rng if t else None)[1]) for t in range(tries))) for c in range(1, n)]


def gains(F, n, tries=1, rng=None):
    return [s - 1 - low - high for s, low, high in cut_data(F, n, tries, rng)]


def least_new(old, m):
    """least number of sets that complete the old sets to a maximal family on m points (SAT)"""
    old = [X for X in old if not initial(X)]
    free = [X for X in range(1 << m) if not initial(X) and X not in old and not any(
        linked(X, T) or linked(T, X) for T in old)]
    if not free:
        return 0
    v = {X: i + 1 for i, X in enumerate(free)}
    nb = {X: [Y for Y in free if linked(X, Y) or linked(Y, X)] for X in free}
    clauses = [[v[X]] + [v[Y] for Y in nb[X]] for X in free] + [[-v[X], -v[Y]] for X in free for Y in nb[X] if X < Y]
    k = 1
    while not Cadical153(bootstrap_with=clauses + CardEnc.atmost(
            lits=list(v.values()), bound=k, top_id=len(free), encoding=EncType.seqcounter).clauses).solve():
        k += 1
    return k


def exact_gains(F, n):
    D = [dual(G, n) for G in F]
    return [sum(gap(G) < c <= top(G) for G in F) - 1 - least_new([G >> n - c for G in D if gap(G) >= n - c], c)
            - least_new([G >> c for G in F if gap(G) >= c], n - c) for c in range(1, n)]


def best_gains(F, n, st, rng):
    """gains, with more effort only if there is no good cut so far"""
    e = gains(F, n)
    if max(e) < 0:
        e = gains(F, n, 30, rng)
    if max(e) < 0:
        st['procedure not enough'] += 1
        e = exact_gains(F, n)
    if max(e) < 0:
        st['NO GOOD CUT'] += 1
        print('   NO GOOD CUT', n, words(F), e, flush=True)
    return e


def words(F):
    return ' '.join(('.' if max(F) >> 9 else '').join(str(i + 1) for i in range(X.bit_length()) if X >> i & 1) for X in F)


def is_maximal(F, n):
    F = set(F)
    return all((X in F) != any(linked(G, X) or linked(X, G) for G in F) for X in range(1 << n) if not initial(X))


def random_family(sp, rng, tilt=3.0):
    w, b = [rng.uniform(-1, 1) for _ in range(sp.n)], tilt * rng.random()
    return complete(sp, sorted(sp.out, key=lambda X: b * rng.random() + sum(w[i] for i in range(sp.n) if X >> i & 1)))


def complete(sp, order):
    F, bad = [], set()
    for X in order:
        if X not in bad:
            F.append(X)
            bad.add(X)
            bad.update(sp.nb[X])
    return F


def families(mode, n, k, seed):
    rng = random.Random(seed)
    random.seed(seed)
    sp, st = Space(n), Counter({'NO GOOD CUT': 0})
    source = (R.maximal_families(sp) if mode == 'all' else R.least_families(n, k, Counter()) if mode == 'least' else
              (random_family(sp, rng) for _ in range(k)))
    good, best = Counter(), Counter()
    for F in source:
        F = list(F)
        st['families'] += 1
        if mode == 'all' and (n <= 5 or rng.random() < .02):
            for c in range(1, n):
                st['completions checked'] += 1
                st['COMPLETION NOT MAXIMAL'] += not is_maximal(sum(up(F, c), []), n - c)
        e = best_gains(F, n, st, rng)
        q, p = max(map(gap, F)) + 1, min(map(top, F)) + 1
        st['neither q nor p - 1 is good'] += e[q - 1] < 0 and e[p - 2] < 0
        st['q is not good'] += e[q - 1] < 0
        good.update(c for c, x in enumerate(e, 1) if x >= 0)
        best[max(e)] += 1
    print(mode, n, dict(st), 'good cuts at:', dict(sorted(good.items())), 'max e:', dict(sorted(best.items())), flush=True)


def descent(n, seconds, seed):
    rng, sp, st, end = random.Random(seed), Space(n), Counter({'NO GOOD CUT': 0}), Counter()

    def score(F):
        e = gains(F, n)
        return max(e), sum(x >= 0 for x in e), sum(e)
    start = time.time()
    while time.time() - start < seconds:
        F = random_family(sp, rng, 2)
        s, stale = score(F), 0
        st['starts'] += 1
        while stale < 60 * n and time.time() - start < seconds:
            X = rng.choice(sp.out)
            rest = sp.out[:]
            rng.shuffle(rest)
            G = complete(sp, [X] + F + rest)
            t = score(G)
            st['steps'] += 1
            stale = 0 if t < s else stale + 1
            if t <= s:
                F, s = G, t
            if s[0] < 0:
                best_gains(F, n, st, rng)
                break
        end[s[:2]] += 1
    print('descent', n, dict(st), '(max e, good cuts) at the end:', dict(sorted(end.items())), flush=True)


def last(n, m, seconds, seed):
    rng, sp, st = random.Random(seed), Space(n), Counter({'LEAST <= -2': 0})
    if not seconds:
        for F in R.maximal_families(sp):
            st['least e = %d' % min(0, exact_gains(F, n)[n - m - 1])] += 1
        print('last', n, m, 'all families (0: e >= 0)', dict(st))
        return

    def score(F):
        return sum(gap(G) < n - m <= top(G) for G in F) - 1 - len(up([dual(G, n) for G in F], m)[1]) - len(up(F, n - m)[1])
    start = time.time()
    while time.time() - start < seconds and st['LEAST <= -2'] < 3:
        F = random_family(sp, rng, 2)
        s, stale = (score(F), len(F)), 0
        st['starts'] += 1
        while stale < 60 * n and time.time() - start < seconds:
            G = complete(sp, [rng.choice(sp.out)] + F + rng.sample(sp.out, len(sp.out)))
            t = score(G), len(G)
            st['steps'] += 1
            stale = 0 if t < s else stale + 1
            if t <= s:
                F, s = G, t
            if t[0] <= -2:
                st['procedure <= -2'] += 1
                if exact_gains(G, n)[n - m - 1] <= -2:
                    st['LEAST <= -2'] += 1
                    print('   LEAST <= -2', n, m, words(G), flush=True)
                    break
    print('last', n, m, dict(st), flush=True)


def noloss(n, k, seed, ends):
    rng = random.Random(seed)
    sp, st, size, best = Space(n), Counter({'NO GOOD CUT': 0}), Counter(), Counter()
    s = Glucose4(bootstrap_with=noloss_clauses(sp, ends == 'ends'))
    while st['families'] < k:
        rate = rng.random() * .3
        s.set_phases([x if rng.random() < rate else -x for x in sp.var.values()])
        if not s.solve():
            break
        m = s.get_model()
        F = [X for X in sp.out if m[sp.var[X] - 1] > 0]
        s.add_clause([-sp.var[X] for X in F])
        e = best_gains(F, n, st, rng)
        st['families'] += 1
        st['ends not good'] += e[0] < 0 and e[-1] < 0
        size[len(F)] += 1
        best[max(e)] += 1
        if st['families'] % 50 == 0 or st['families'] == k:
            print('noloss', n, ends, dict(st), 'members:', dict(sorted(size.items())), 'max e:',
                  dict(sorted(best.items())), flush=True)


def special():
    def read(text, sep):
        return [sum(1 << int(x) - 1 for x in (w.split(sep) if sep else w)) for w in text.split()]
    F7 = read('34 2356 12357 123467 13567 124567', '')
    D7 = [dual(G, 7) for G in F7]
    F15 = D7 + [1 << 7, (1 << 15) - 1 - (1 << 7)] + [255 | G << 8 for G in F7]
    # no good cut by the procedure, but six good cuts with the least completions
    pair = [read(w, '.') for w in (
        '3 1.5.6 7 2.4.5.6.8 5.6.9 1.2.3.5.9.10 1.2.3.4.5.8.9.11 1.2.3.4.5.6.7.8.10.11 1.2.4.5.8.9.10.11 1.2.3.4.6.8.9.10.11',
        '3 2.5.6 7 1.4.5.6.8 5.6.9 1.2.3.4.5.8.9.10 1.2.3.5.9.11 1.2.3.4.5.6.7.8.10.11 1.2.4.5.8.9.10.11 1.2.3.4.6.8.9.10.11')]
    for i, F in enumerate(pair, 1):
        print('special', f'C{i} members', len(F), 'maximal' if is_maximal(F, 11) else 'NOT MAXIMAL', 'procedure:',
              gains(F, 11, 30, random.Random(1)), 'least:', exact_gains(F, 11), flush=True)
    for name, n, F in (('A', 11, read(R.FAMILY_A, '.')), ('B', 11, read(R.FAMILY_B, '.')), ('7 points', 7, F7),
                       ('7 points, dual', 7, D7), ('15 points', 15, F15)):
        print('special', name, 'members', len(F), 'e(c):', gains(F, n, 10, random.Random(1)),
              *(['least:', exact_gains(F, n)] if name == 'B' else []), flush=True)


def few_crossing(sp, crossing, bound):
    """a maximal family with at most `bound` members in `crossing`, or None"""
    s = Cadical153(bootstrap_with=sp.maximal())
    lits = [sp.var[X] for X in crossing]
    if bound < len(lits):
        for clause in (CardEnc.atmost(lits=lits, bound=bound, top_id=len(sp.out), encoding=EncType.seqcounter).clauses
                       if bound else [[-x] for x in lits]):
            s.add_clause(clause)
    if not s.solve():
        return None
    m = s.get_model()
    return [X for X in sp.out if m[sp.var[X] - 1] > 0]


def cuts(n, k):
    sp, st = Space(n), Counter(bad=0)
    for C in combinations(range(1, n), k):
        st['sets of cuts'] += 1
        F = few_crossing(sp, [X for X in sp.out if any(gap(X) < c <= top(X) for c in C)], k - 1)
        if F:
            st['bad'] += 1
            print('   BAD', C, ' '.join(map(R.show, F)))
    print('cuts', n, k, dict(st), flush=True)


def partitions(n):
    sp, st = Space(n), Counter(bad=0)

    def parts(i, classes):
        if i == n:
            yield list(classes)
            return
        for j in range(len(classes)):
            classes[j] |= 1 << i
            yield from parts(i + 1, classes)
            classes[j] &= ~(1 << i)
        yield from parts(i + 1, classes + [1 << i])
    star = {X: X >> gap(X) << gap(X) | 1 << gap(X) for X in sp.out}
    for classes in parts(0, []):
        if len(classes) > 1:
            st['partitions'] += 1
            F = few_crossing(sp, [X for X in sp.out if all(star[X] & ~B for B in classes)], len(classes) - 2)
            if F:
                st['bad'] += 1
                print('   BAD', list(map(R.show, classes)), ' '.join(map(R.show, F)))
    print('partitions', n, dict(st), flush=True)


if __name__ == '__main__':
    mode, args = sys.argv[1], [int(x) if x.isdigit() else x for x in sys.argv[2:]]
    if mode in ('least', 'random'):
        families(mode, *args)
    elif mode == 'all':
        families(mode, args[0], 0, 1)
    else:
        {'descent': descent, 'last': last, 'noloss': noloss, 'special': special, 'cuts': cuts,
         'partitions': partitions}[mode](*args)
