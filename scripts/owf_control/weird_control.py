#!/usr/bin/env python3
"""Session 257: positive control of the MAIN search code (scripts/odd_weird_family.py and .c).  Does it report weird numbers when there are any?

For odd n every test so far could only show "no violation": there is no odd weird number in reach, so a program that always
answers "closed" would pass too (scripts/family_bruteforce_check.py has this defect).  Here the same functions start from the prefix
2^E instead of 3^E, where weird numbers exist and are known.  The search itself is never run: no root of 3, no checkpoint.

How: search() runs unchanged, but when family() rejects a number M q^e, the number is recorded and the family goes on with the next
prime; and when it leaves a family open because it finds no structure in the subset sums, the family is noted and counted as done.
"Closed" then means: every completion is deficient, or pseudoperfect, or a multiple of a non-deficient number with fewer primes, or a
multiple of a recorded number, or in an open family.  So, for the numbers with K distinct primes and exactly 2^E,
  1. the search has to end closed;
  2. every PRIMITIVE weird number of the root has to be recorded or in an open family: a family that is closed without a word must not
     contain one.  The list comes from scripts/root_indep/enum_root.py, which shares no code with the search and agrees with OEIS
     (scripts/root_indep/weird_control.py);
  3. any other recorded number has to be weird but not primitive, or pseudoperfect (the search gave up on it, which is safe).
     Both kinds are decided here by a plain subset-sum bitset, and counted;
  4. Python and C record the same numbers and open families with the same counters, in the three arithmetic modes of C (PSLOW 0, 1, 2);
  5. with the original family(), the search from 2^E does not end closed.
The program stores subset sums exactly below C = 2^15 and an interval above.  Powers of 2 times a large prime never have that interval, so
many families stay open with the real C.  The test therefore also runs with C = 2^20 (nearly everything exact) and with small C
(the compressed form is used for small M, where weird numbers are frequent).
Star loop (rejections of M q^e with e >= 2 are rare): `digits` compares, for small M, q, e and EVERY target x, the digit search
with a plain bitset of the subset sums of the proper divisors of M q^e.  Here about half of the answers have to be "no".
The compressed form of the subset sums never meets a weird number in base 2 (those families stay open), so it has two tests of its own,
with small C and odd and even M, both against a plain bitset:
  `mq`       pp_Mq(q, M, D) for arbitrary D, not only D = 2M - sigma(M): then "no" is a frequent right answer;
  `windows`  every prime q <= q_top that family() does NOT test one by one has to satisfy the criterion with a = 0, also for other D.
Two tests of the wiring:
  `tree`     every node of the base-2 searches is logged, and an independent check rebuilds the coverage from the definitions: bounds of the
             children, every prime and every exponent visited, and the stop only where the next actual primes give an abundancy < 2;
  `star`     one call of family() with arbitrary D and arbitrary bound U, against a specification of its answer that uses only plain sets:
             the first prime it has to reject (with its exponent), or open, or closed.
`mutants` damages the C code on purpose, one change at a time, and says which test notices.

Usage: python3 -I scripts/owf_control/weird_control.py [search] [digits] [mq] [windows] [tree] [star] [mutants]     (default: all)
Needs gcc and GMP.  Exit code: 0 = everything as expected, 1 = a problem (printed).
"""
import ast
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from math import prod

HERE = os.path.dirname(os.path.abspath(__file__))
PY, C = (os.path.join(HERE, '..', 'odd_weird_family.' + x) for x in ('py', 'c'))
ENUM = os.path.join(HERE, '..', 'root_indep', 'enum_root.py')
ROOTS = [(3, e) for e in range(1, 10)] + [(4, e) for e in range(1, 5)] + [(5, 1)]
CS = (32768, 1 << 20, 2048, 512, 128)  # the constant C of the program; the first one is the real value
OPENMAX = 3  # as in harness.c
HOOKS = [('if (j == 1) return family(L, M, sigma, un, ud, q0);', 'if (j == 1) return family_collect(L, M, sigma, un, ud, q0);'),
         ('if (!pp_Mq(q, M, D, ps)) {', 'if (!mq_hook(q, M, D, ps)) {'),
         ('  return search1(L, M, sigma, un, ud, j, q0);\n', '  return node_hook(L, M, sigma, un, ud, j, q0);\n')]
bad = []


def problem(text):
    bad.append(text)
    print('  PROBLEM', text, flush=True)


def sig(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def once(src, old, new):
    assert src.count(old) == 1, (src.count(old), old)
    return src.replace(old, new)


# --- plain truth, for the recorded numbers that are not in the list --------------------------------------------------------------
def divisors(f):
    ds = [1]
    for p, e in f:
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)


def subset_sums(ds, top):
    b, mask = 1, (1 << (top + 1)) - 1
    for d in ds:
        b |= (b << d) & mask
    return b


def is_weird(f):
    n = prod(p ** e for p, e in f)
    r = prod(sig(p, e) for p, e in f) - 2 * n  # n is pseudoperfect iff its abundance r is a sum of distinct divisors
    return r > 0 and not subset_sums([d for d in divisors(f) if d <= r], r) >> r & 1


def is_primitive(f):
    n, s = prod(p ** e for p, e in f), prod(sig(p, e) for p, e in f)
    return all(s // sig(p, e) * sig(p, e - 1) < 2 * (n // p) for p, e in f)


# --- the two versions of the code under test ---------------------------------------------------------------------------------------
def python_functions(c):
    src = open(PY, encoding='utf8').read().split('k=int(sys.argv[1])')[0]
    g = {'__name__': 'owf_functions'}
    exec(compile(src, 'odd_weird_family.py', 'exec'), g)
    g.update(k=None, CK=None, CKDEPTH=3, START3=1, STOP3=0, t=time.time(), C=c)
    return g


def run_python(k, e, c):
    g = python_functions(c)
    real, st, rec, compressed = g['family'], g['st'], [], set()

    def family(f, m, s, un, ud, q0):
        while True:
            st['fail'].clear()
            if real(f, m, s, un, ud, q0):
                return True
            if not st['fail']:
                return False
            x = parse(st['fail'][-1])
            if x[0] == 'nostruct':
                region = un * m > s * ud
                if region and max((a for _, a in f[1:]), default=0) < OPENMAX:
                    return False
                rec.append(('region' if region else 'exact', x[1]))
                return True
            rec.append(x)
            if g['PC'][tuple(f)][1] is not None:
                compressed.add(number(x[1]))
            q0 = x[1][-1][0] + 2

    g['family'] = family
    m = 2 ** e
    r = g['search']([(2, e)], m, 2 * m - 1, 2 * m - 1, m, k - 1, 3)
    return r, rec, tuple(st[x] for x in ('n', 'fam', 'qchk', 'star')), compressed


def build(tmp, patches=(), c=CS[0]):
    src = open(C, encoding='utf8').read()
    for old, new in [*HOOKS, ('#define CB 32768L', f'#define CB {c}L'), *patches]:
        src = once(src, old, new)
    with open(os.path.join(tmp, 'owf_patched.inc'), 'w', encoding='utf8') as h:
        h.write(src)
    exe = os.path.join(tmp, f'harness{c}')
    subprocess.run(['gcc', '-O2', '-w', '-I', tmp, '-o', exe, os.path.join(HERE, 'harness.c'), '-lgmp'], check=True)
    return exe


def parse(x):
    """('Mq', prefix, q), ('star', prefix, q, e) or ('nostruct', prefix) -> (tag, factorisation)"""
    return x[0], tuple(x[1]) + (((x[2], x[3] if x[0] == 'star' else 1),) if x[0] != 'nostruct' else ())


def run_c(exe, k, e, what='search', pslow=0, timeout=900):
    out = subprocess.run([exe, what, str(k), str(e)], capture_output=True, text=True, timeout=timeout, env=dict(os.environ, PSLOW=str(pslow)))
    if out.returncode:
        return None, [], (out.returncode, out.stderr[-200:])
    lines = out.stdout.splitlines()
    end = re.fullmatch(r'END (True|False) n=(\d+) fam=(\d+) qchk=(\d+) star=(\d+)', lines[-1])
    rec = []
    for x in lines[:-1]:
        word, rest = x.split(' ', 1)
        if word == 'REC':
            rec.append(parse(ast.literal_eval(rest)))
        else:
            word, rest = rest.split(' ', 1)
            rec.append((word, parse(ast.literal_eval(rest))[1]))
    return end[1] == 'True', rec, tuple(int(end[i]) for i in range(2, 6))


def known(k, e):
    out = subprocess.run([sys.executable, '-I', ENUM, str(k), str(e), '--base=2', '--list'], capture_output=True, text=True).stdout
    m = re.search(r'^K=.*primitive non-deficient (\d+), weird (\d+).*?, unknown 0', out, re.M)
    w = {int(x) for x in re.findall(r'^(\d+) WEIRD ', out, re.M)}
    assert m and int(m[2]) == len(w)
    return w


def number(f):
    return prod(p ** e for p, e in f)


def split(rec):
    """recorded numbers {n: factorisation}, and a function: is this factorisation in an open family?"""
    rejected = {number(f): f for t, f in rec if t in ('Mq', 'star')}
    opened = {}
    for t, f in rec:
        if t in ('exact', 'region'):
            opened.setdefault(tuple(p for p, _ in f), []).append((t, f))

    def is_open(n):
        g = factor(n)
        return any(all(a == b if t == 'exact' else a >= b for (_, a), (_, b) in zip(g, f)) for t, f in opened.get(tuple(p for p, _ in g[:-1]), ()))
    return rejected, is_open


def factor(n):
    f, p = [], 2
    while p * p <= n:
        a = 0
        while n % p == 0:
            n, a = n // p, a + 1
        if a:
            f.append((p, a))
        p += 1
    return f + [(n, 1)] if n > 1 else f


# --- the tests ------------------------------------------------------------------------------------------------------------------------
def test_search(tmp, lists):
    for c in CS:
        exe = build(tmp, c=c)
        total, tags, nodes = dict.fromkeys(('reported', 'reported from the compressed form', 'in an open family', 'other weird', 'gave up'), 0), {}, 0
        for k, e in ROOTS:
            want = lists[k, e]
            r, rec, st, compressed = run_python(k, e, c)
            rejected, is_open = split(rec)
            total['reported'] += len(want & set(rejected))
            total['reported from the compressed form'] += len(want & compressed)
            rest = {n for n in want if n not in rejected}
            lost = {n for n in rest if not is_open(n)}
            total['in an open family'] += len(rest - lost)
            if lost:
                problem(f'C={c} K={k} 2^{e}: closed over the weird numbers {sorted(lost)[:5]}')
            if not r:
                problem(f'C={c} K={k} 2^{e}: Python search did not end closed')
            for n, f in rejected.items():
                if n not in want:
                    w = is_weird(f)
                    if w and is_primitive(f):
                        problem(f'{n} is primitive and weird but not in the list')
                    total['other weird' if w else 'gave up'] += 1
            for mode in (0, 1, 2):
                if (x := run_c(exe, k, e, pslow=mode)) != (r, rec, st):
                    problem(f'C={c} K={k} 2^{e} PSLOW={mode}: C differs from Python: {x[0]}, {len(x[1])} records, {x[2]} against {r}, {len(rec)}, {st}')
            if want and run_c(exe, k, e, 'first')[0]:
                problem(f'C={c} K={k} 2^{e}: the original family() ends closed')
            for t, _ in rec:
                tags[t] = tags.get(t, 0) + 1
            nodes += st[0]
        print(f'search, C = {c}: {sum(map(len, lists.values()))} known primitive weird numbers: {total}; {nodes} nodes, records by kind {tags}', flush=True)


DIGIT_TOP, STEP = 4000, 9973


def digit_cases():
    """(step, M's factorisation + (q, e)): all M with up to 3 prime powers (2 allowed), q the next one or two primes, e = 2 or 3, with
    sigma(N) - N <= DIGIT_TOP, every target; plus three M whose subset sums are stored in compressed form (sum >= 2^16), every STEP-th target."""
    ps = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    out = []

    def rec(f, start):
        if f:
            for q in [p for p in ps if p > f[-1][0]][:2]:
                for e in (2, 3):
                    g = f + [(q, e)]
                    if prod(sig(p, a) for p, a in g) - number(g) <= DIGIT_TOP:
                        out.append((1, g))
        if len(f) < 3:
            for i in range(start, len(ps)):
                a = 1
                while number(f) * ps[i] ** (a + 2) <= DIGIT_TOP:
                    rec(f + [(ps[i], a)], i + 1)
                    a += 1
    rec([], 0)
    return out, [(STEP, [(3, 6), (5, 3), (7, 2)]), (STEP, [(2, 14), (3, 2), (5, 2)]), (STEP, [(3, 4), (5, 2), (7, 1), (11, 1), (13, 2)])]


def test_digits(exe, quiet=False, big=True):
    small, large = digit_cases()
    cases = small + (large if big else [])
    text = ''.join(f'{step} {len(f) - 1} ' + ' '.join(f'{p} {e}' for p, e in f) + '\n' for step, f in cases)
    truth = []
    for step, f in cases:
        top = prod(sig(p, e) for p, e in f) - number(f)
        b = subset_sums(divisors(f)[:-1], top)
        truth.append([b >> x & 1 for x in range(0, top + 1, step)])
    wrong = gave = 0
    for mode in (0, 1, 2) if not quiet else (0,):
        run = subprocess.run([exe, 'digits'], input=text, capture_output=True, text=True, timeout=600, env=dict(os.environ, PSLOW=str(mode)))
        out = run.stdout.splitlines()
        if run.returncode or len(out) != len(cases):
            return 'the harness stopped early' if quiet else problem('digits: the harness stopped early')
        for t, line in zip(truth, out):
            if line == 'DIG none':
                problem('digits: no structure')
                continue
            g, bits = line.split()[1:]
            assert len(bits) == len(t)
            gave += int(g)
            wrong += sum(a == '1' and not b for a, b in zip(bits, t))                       # accepted but false: never allowed
            wrong += max(0, sum(a == '0' and b for a, b in zip(bits, t)) - int(g))           # refused but true: only after a give-up
    if quiet:
        return f'{wrong} wrong answers' if wrong else ''
    n, yes = sum(map(len, truth)), sum(map(sum, truth))
    print(f'digits: {len(cases)} numbers M q^e, {n} targets ({n - yes} of them impossible), 3 arithmetic modes: {wrong} wrong, {gave} give-ups', flush=True)
    if wrong:
        problem(f'digits: {wrong} wrong answers')


SMALL_C = (128, 512, 2048)


def deficient(top):
    """Factorisations of all deficient M <= top with 2 to 4 prime factors from a short list (2 allowed)."""
    ps, out = [2, 3, 5, 7, 11, 13, 17, 19, 23], []

    def rec(f, m, s, start):
        if s >= 2 * m:
            return
        if len(f) >= 2:
            out.append((f, m, s))
        if len(f) < 4:
            for i in range(start, len(ps)):
                a = 1
                while m * ps[i] ** a <= top:
                    rec(f + [(ps[i], a)], m * ps[i] ** a, s * sig(ps[i], a), i + 1)
                    a += 1
    rec([], 1, 1, 0)
    return out


def ask(exe, mode, lines, pslow=0):
    run = subprocess.run([exe, mode], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=600, env=dict(os.environ, PSLOW=str(pslow)))
    out = [[int(x) for x in y.split()[1:]] for y in run.stdout.splitlines()]
    return out if run.returncode == 0 and len(out) == len(lines) else None


def test_mq(tmp, patches=(), quiet=False):
    """pp_Mq(q, M, D): is there a in P with (D + a) q in P or P + M?  D and q arbitrary (q odd), D q <= sigma(M).  Half of the cases put
    D q into the zones where the compressed form has holes: just below sigma(M), and around the gap between P and P + M."""
    rng = random.Random(257)
    cases = []
    for f, m, s in deficient(12000):
        p, w = subset_sums(divisors(f)[:-1], s - m), 60
        for i in range(12):
            if i % 2:
                x = rng.choice((s - rng.randrange(min(w, s)), rng.randrange(max(1, s - m - w), min(s, m + w) + 1)))
                q = max(y for y in range(1, x + 1, 2) if x % y == 0) if x < 400 else max([x // y for y in range(1, 200) if x % y == 0 and x // y % 2] or [1])
                if q < 3:
                    continue
                d = x // q
            else:
                q = 2 * rng.randrange(2, 60) + 1
                d = max(1, (s - rng.randrange(s)) // q)
            truth = any(p >> a & 1 and (p >> (d + a) * q & 1 or ((d + a) * q >= m and p >> (d + a) * q - m & 1)) for a in range(max(-1, min(s - m, s // q - d)) + 1))
            cases.append((f, m, s, d, q, truth))
    lines = [f'{d} {q} {len(f)} ' + ' '.join(f'{p} {e}' for p, e in f) for f, m, s, d, q, truth in cases]
    wrong = 0
    for c in SMALL_C + CS[:1]:
        exe, g = build(tmp, patches, c), python_functions(c)
        count = {}
        for mode in (0, 1, 2) if not quiet else (0,):
            out = ask(exe, 'mq', lines, mode)
            if out is None:
                return 'the harness stopped early' if quiet else problem('mq: the harness stopped early')
            for (f, m, s, d, q, truth), (form, answer) in zip(cases, out):
                if form >= 0:
                    wrong += answer != truth
                    if mode == 0:
                        count[form, truth] = count.get((form, truth), 0) + 1
        if not quiet:
            for (f, m, s, d, q, truth), (form, _) in zip(cases, out):
                ps = g['Pstruct0'](f, m, s)
                if (-1 if ps is None else int(ps[1] is not None)) != form:
                    problem(f'mq C={c}: Python and C store {f} differently')
                elif ps is not None and g['pp_Mq'](q, m, d, ps) != truth:
                    problem(f'mq C={c}: Python is wrong for M={f} D={d} q={q}')
            print(f'mq, C = {c}: compressed form {count.get((1, True), 0)} yes, {count.get((1, False), 0)} no; exact form {count.get((0, True), 0)} yes, '
                  f'{count.get((0, False), 0)} no; {wrong} wrong in C so far (3 arithmetic modes)', flush=True)
    if wrong and not quiet:
        problem(f'mq: {wrong} wrong answers')
    return f'{wrong} wrong answers' if wrong else ''


def test_windows(tmp, patches=(), quiet=False):
    """Primes q0 <= q <= q_top that family() does not test: D q has to be in P or P + M.  The real D hardly ever puts D q into a hole near
    the ends of P (it would nearly be an odd weird number), so family() also gets other values of D (see harness.c)."""
    sieve = python_functions(128)['SV']
    wrong = 0
    for c in SMALL_C:
        g, tested = python_functions(c), []
        g['pp_Mq'] = lambda q, m, d, ps: tested.append(q) or True
        cases = []
        for f, m, s in deficient(12000):
            ps = g['Pstruct'](f, m, s)
            if ps is not None and ps[1] is not None:
                cases += [(f, m, s, d) for d in (0, 1, 2, 3, 4, 6, 10, 17, 40, 150)]
        out = ask(build(tmp, patches, c), 'windows', [f'{d} 3 {len(f)} ' + ' '.join(f'{p} {e}' for p, e in f) for f, m, s, d in cases])
        if out is None:
            return 'the harness stopped early' if quiet else problem('windows: the harness stopped early')
        skipped, holes = 0, [0, 0, 0]
        for (f, m, s, d), (form, *qs) in zip(cases, out):
            top = s - m
            sums, seen = subset_sums(divisors(f)[:-1], top), set(qs)
            m1 = top + d if d else m
            if not quiet:
                tested.clear()
                g['Pstruct'](f, m, s)
                g['family'](list(f), m1, top + m1, top + m1, m1, 3)
                if tested != qs or form != 1:
                    problem(f'windows C={c}: Python and C test different primes for {f}, D = {d}')
            d1 = m1 - top
            for q in range(3, (top + m1) // d1 + 1, 2):
                if sieve[q]:
                    x = d1 * q
                    good = x <= top and sums >> x & 1 or x >= m1 and sums >> x - m1 & 1
                    if q not in seen:
                        skipped += 1
                        wrong += not good
                    elif not good:
                        holes[0 if 2 * x < top else 1 if 2 * (x - m1) < top else 2] += 1
        if not quiet:
            print(f'windows, C = {c}: {len(cases)} pairs (M, D) in compressed form, {skipped} primes not tested one by one, {wrong} of them unjustified so far; '
                  f'among the tested ones, D q is in a hole {holes[0]} + {holes[1]} + {holes[2]} times (three windows)', flush=True)
    if wrong and not quiet:
        problem(f'windows: {wrong} primes skipped without reason')
    return f'{wrong} primes skipped without reason' if wrong else ''


def test_tree(tmp, patches=(), quiet=False, roots=ROOTS):
    exe = build(tmp, patches, CS[1])
    prime = python_functions(CS[1])['SV']
    nodes = wrong = 0

    def next_prime(x):
        while not prime[x]:
            x += 1
        return x

    def check(node, children):
        """node = (U, j, q0, M, sigma, f), answered True by the loop over q; children = [(node, result)] in order"""
        u, j, q0, m, s, f = node
        i, q = 0, next_prime(q0)
        while True:
            bound, r = u, q
            for _ in range(j):
                bound, r = bound * Fraction(r, r - 1), next_prime(r + 1)
            if i == len(children):
                return bound < 2                                  # stopping here is right only if every completion is deficient
            e = 1
            while True:                                           # region (q, >= e); if it stays open, exact (q, e), then e + 1
                if i >= len(children):
                    return False
                (u1, *rest), closed = children[i]
                want = [j - 1, rest[1], m * q ** e, s * sig(q, e), f + ((q, e),)]
                if u1 != u * Fraction(q, q - 1) or rest != want or not q < rest[1] <= next_prime(q + 1):
                    return False
                i += 1
                if closed:
                    break
                if i >= len(children):
                    return False
                (u1, *rest), closed = children[i]
                if u1 != u * Fraction(sig(q, e), q ** e) or rest != want or not closed:
                    return False
                i, e = i + 1, e + 1
            q = next_prime(q + 1)

    for k, e in roots:
        out = subprocess.run([exe, 'tree', str(k), str(e)], capture_output=True, text=True, timeout=600).stdout.splitlines()
        stack, top = [], None
        for x in out:
            if x.startswith('N '):
                _, un, ud, j, q0, m, s, *f = map(int, x.split()[1:])
                stack.append(((Fraction(un, ud), j, q0, m, s, tuple(zip(f[::2], f[1::2]))), []))
            elif x.startswith('R '):
                node, children = stack.pop()
                nodes += 1
                if x == 'R 1' and node[1] >= 2 and node[4] < 2 * node[3]:
                    wrong += not check(node, children)
                (stack[-1][1] if stack else [top := (node, x)]).append((node, x == 'R 1'))
        m = 2 ** e
        if top != ((Fraction(2 * m - 1, m), k - 1, 3, m, 2 * m - 1, ((2, e),)), 'R 1'):
            wrong += 1
    if quiet:
        return f'{wrong} nodes not covered' if wrong else ''
    print(f'tree: {len(roots)} searches from 2^E, {nodes} nodes, {wrong} closed without full coverage', flush=True)
    if wrong:
        problem(f'tree: {wrong} nodes not covered')


def family_spec(sums, top, m, un, ud, q0, prime):
    """What family() has to answer for P = `sums` (bitset, largest element top), M = m: '1 -', '0 -' (open) or '0 , q[, e])'."""
    s, d = top + m, m - top
    whole = sums | sums << m                                       # P and P + M
    q = q0
    while un * q >= 2 * ud * (q - 1) or q <= s // d:
        if prime[q]:
            if q <= s // d:
                if not any(sums >> a & 1 and whole >> (d + a) * q & 1 for a in range(s // q - d + 1)):
                    return f'0 , {q})'
            else:
                e = 1
                while s * sig(q, e) < 2 * m * q ** e:              # M q^e deficient: fine only if the bound excludes this exponent
                    if un * sig(q, e) >= 2 * ud * q ** e:
                        return '0 -'
                    e += 1
                r = {s * sig(q, e) - 2 * m * q ** e}               # remainders after each digit, all choices at once
                for _ in range(e):
                    r = {(x - y) // q for x in r for y in range(x % q, min(x, s) + 1, q) if whole >> y & 1}
                if not any(x <= top and sums >> x & 1 for x in r):
                    return f'0 , {q}, {e})'
        q += 1
    return '1 -'


def test_star(tmp, patches=(), quiet=False):
    prime = python_functions(128)['SV']
    cases = []
    for f, m, s in deficient(1000):
        top, n = s - m, 0
        sums = subset_sums(divisors(f)[:-1], top)
        for d in range(1, 400):
            last = (2 * top + d) // d                              # q_top for M' = top + d
            q = next((x for x in (last + 1, last + 2) if prime[x]), 0)
            if last < 5 or not q:
                continue
            m1 = top + d
            for b in (q, last + 12):
                un, ud = 4 * b - 2, 2 * b + 1                      # U q/(q - 1) >= 2 exactly for q <= b: the loop has to go on up to b
                if (top + m1) * ud <= un * m1:                     # U may not be below sigma'/M'
                    cases.append((f, d, last, un, ud, family_spec(sums, top, m1, un, ud, last, prime)))
                    n += 1
            if n >= 12:
                break
    lines = [f'{d} {q0} {un} {ud} {len(f)} ' + ' '.join(f'{p} {e}' for p, e in f) for f, d, q0, un, ud, _ in cases]
    wrong = gave = 0
    kinds = {}
    for c in (128, 32768):
        exe, g = build(tmp, patches, c), python_functions(c)
        run = subprocess.run([exe, 'star'], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=300)
        out = [x.split(' ', 2)[1:] for x in run.stdout.splitlines()]
        if len(out) != len(cases):
            return 'the harness stopped early' if quiet else problem('star: the harness stopped early')
        for (f, d, q0, un, ud, want), (form, answer) in zip(cases, out):
            if form == '-1':
                continue
            if answer != want:
                gave += answer.count(',') == 2 and want == '1 -'   # a rejection of M q^e where the truth is "closed": a give-up, or an error
                wrong += not (answer.count(',') == 2 and want == '1 -')
            key = {0: {'1 -': 'closed', '0 -': 'open'}.get(want), 1: 'reject M q', 2: 'reject M q^e'}[want.count(',')]
            kinds[key] = kinds.get(key, 0) + 1
            if not quiet:
                g['st']['fail'].clear()
                top = prod(sig(p, e) for p, e in f) - number(f)
                g['Pstruct'](list(f), number(f), top + number(f))
                r = g['family'](list(f), top + d, 2 * top + d, un, ud, q0)
                x = g['st']['fail'][-1][2:] if g['st']['fail'] else ()
                if f'{int(r)} ' + (', ' + ', '.join(map(str, x)) + ')' if x else '-') != answer:
                    problem(f'star C={c}: Python and C differ for {f} D={d}')
    if quiet:
        return f'{wrong} wrong answers' if wrong else ''
    print(f'star: {sum(kinds.values())} calls of family(), right answers {kinds}; {wrong} wrong, {gave} rejections more than necessary', flush=True)
    if wrong:
        problem(f'star: {wrong} wrong answers')


MUTANTS = [
    ('family() always closed', [('  st_fam++;\n  int res = 0;', '  st_fam++;\n  return 1;\n  int res = 0;')]),
    ('pp_Mq always yes', [('if (!mq_hook(q, M, D, ps)) {', 'if (mq_hook(q, M, D, ps), 0) {')]),
    ('middle window (between P and P + M) not tested', [('mpz_add_ui(whi[1], whi[1], 1);', 'mpz_set_ui(whi[1], 0);')]),
    ('last window not tested', [('      mpz_set(whi[2], qtop);', '      mpz_set_ui(whi[2], 0);')]),
    ('first window not tested', [('else mpz_set(whi[0], t);', 'else mpz_set_ui(whi[0], 0);')]),
    ('last prime of the uncompressed window skipped', [('mpz_set(whi[0], qtop); }\n    else {', 'mpz_sub_ui(whi[0], qtop, 2); }\n    else {')]),
    ('compressed form: interval starts one too low', [('  ps->c = c;\n  u128 Sj = T;', '  if (c > 0) c--;\n  ps->c = c;\n  u128 Sj = T;')]),
    ('compressed form: chain condition too loose', [('u128 lim = Sj - 2 * (u128)c + 1;', 'u128 lim = Sj + 1;')]),
    ('subset sums of P + M taken as all of [M, sigma]', [('      if (inP(t, ps)) { res = 1; goto out; }', '      if (mpz_sgn(t) >= 0) { res = 1; goto out; }')]),
    ('exponents start at 2', [('long e = top3 ? START3 : 1;', 'long e = top3 ? START3 : 2;')]),
    ('next prime starts at q + 4', [('mpz_add_ui(q2, q, 2);', 'mpz_add_ui(q2, q, 4);')]),
    ('rule 1 with strides 2i + 1', [('mpz_add_ui(g, q, 2 * i); mpz_mul(a, a, g);', 'mpz_add_ui(g, q, 2 * i + 1); mpz_mul(a, a, g);')]),
    ('region child with the exact bound', [('mpz_mul(an, un, q);\n      mpz_sub_ui(ad, q, 1); mpz_mul(ad, ad, ud);', 'mpz_mul(an, un, s);\n      mpz_mul(ad, ud, pe);')]),
    ('q_top one too small', [('mpz_fdiv_q(qtop, sigma, D);', 'mpz_fdiv_q(qtop, sigma, D); mpz_sub_ui(qtop, qtop, 1);')]),
    ('star: every abundant M q^e accepted', [('if (!pp_Mqe(q, e, M, ps)) {', 'if (0) {')]),
    ('digit search: last digit not tested', [('if (i == g_e) return inP(x, g_ps);', 'if (i == g_e) return 1;')]),
    ('digit search: digits may use M twice', [('if (inQ(s0, *g_M, g_ps)) {', 'if (1) {')]),
    ('star loop with the parity bug of 2026-11-23', [('if (mpz_even_p(q)) mpz_add_ui(q, q, 1); /* parity fix', '/* parity fix')]),
]


def test_mutants(lists):
    for name, patches in MUTANTS:
        with tempfile.TemporaryDirectory() as tmp:
            notes, slow = [], False
            for c in CS[:2] + (512,):
                exe = build(tmp, patches, c)
                for k, e in [(3, 1), (3, 3), (4, 1), (4, 2), (4, 3)]:
                    try:
                        r, rec, st = run_c(exe, k, e, timeout=30)
                    except subprocess.TimeoutExpired:
                        slow = True
                        break
                    if r is None:
                        notes.append(f'C={c} K={k} 2^{e}: the program stops with an error')
                        continue
                    rejected, is_open = split(rec)
                    lost = [n for n in lists[k, e] if n not in rejected and not is_open(n)]
                    if lost:
                        notes.append(f'C={c} K={k} 2^{e}: {len(lost)} of {len(lists[k, e])} lost')
                if slow:
                    break
            d = test_digits(build(tmp, patches), quiet=True, big=False)
            for what, d in (('digits', d), ('mq', test_mq(tmp, patches, quiet=True)), ('windows', test_windows(tmp, patches, quiet=True)),
                            ('tree', test_tree(tmp, patches, quiet=True, roots=[(3, 3), (4, 2), (4, 3), (5, 1)])), ('star', test_star(tmp, patches, quiet=True))):
                if d:
                    notes.append(f'{what}: {d}')
        print(f'mutant "{name}":', f'CAUGHT ({len(notes)} tests), ' + '; '.join(notes[:2] + notes[2:][-1:]) if notes else 'not noticed', '(one run did not end)' if slow else '', flush=True)


def main():
    what = sys.argv[1:] or ['search', 'digits', 'mq', 'windows', 'tree', 'star', 'mutants']
    lists = {r: known(*r) for r in ROOTS} if {'search', 'mutants'} & set(what) else {}
    with tempfile.TemporaryDirectory() as tmp:
        if 'search' in what:
            test_search(tmp, lists)
        if 'digits' in what:
            test_digits(build(tmp))
        if 'mq' in what:
            test_mq(tmp)
        if 'windows' in what:
            test_windows(tmp)
        if 'tree' in what:
            test_tree(tmp)
        if 'star' in what:
            test_star(tmp)
    if 'mutants' in what:
        test_mutants(lists)
    print(f'{len(bad)} problem(s)')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
