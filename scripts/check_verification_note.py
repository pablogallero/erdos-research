#!/usr/bin/env python3
"""Sessions 248 and 251: mechanical consistency check of paper/omega6-verification.md (run it again on CLOSED day).

It checks the note against the repository, not the mathematics:
  * every `X.lean` named in the note exists, and is imported by ErdosResearchExtra.lean or (if the note says "default")
    by ErdosResearch.lean;
  * every path under scripts/, notes/, deploy/, paper/ named in the note exists;
  * every Lean name in the note (backticked snake_case) is declared in ErdosResearch/ (names of third-party code: THIRD);
  * the figures that can be recomputed from data in the repository appear in the note: nodes of the closed roots, the
    22 110 180 numbers / 819 units of the second program, its omega = 5 total, the bounded-exponent total, the sampled completions;
  * once the search is closed (roots 1..E-1 DONE and E CLOSED, or 1..51 DONE), no [CLOSED...] placeholder and no "State on" line is left;
  * the witness for E* > 50, the 3-free product, and the Miller-Rabin bound (psi_12 is composite and passes the 12 bases).

Usage: python3 -I scripts/check_verification_note.py [--axioms OUT.lean]
  --axioms writes a Lean file with `#print axioms` for every cited theorem; run it with
  `lake env lean OUT.lean` after `lake build ErdosResearchExtra` and look for anything but propext / Classical.choice / Quot.sound.
Exit code: 0 = consistent, 1 = at least one problem (printed).
"""
import ast
import glob
import os
import re
import sys
from fractions import Fraction as F
from math import prod

os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
NOTE = open('paper/omega6-verification.md', encoding='utf8').read()
THIRD = {'find_minA_fixed', 'enum_pareto'}  # functions of Kawane's C++ code
B12 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
bad = []


def check(ok, what):
    print('ok ' if ok else 'BAD', what)
    if not ok:
        bad.append(what)


def grouped(n):
    return f'{n:,}'.replace(',', ' ')


# --- Lean files and names -------------------------------------------------------------------------------------------
SRC = {f: open(f, encoding='utf8').read() for f in glob.glob('ErdosResearch/*.lean') + ['Challenge.lean']}
EXTRA, DEFAULT = (open(f, encoding='utf8').read() for f in ('ErdosResearchExtra.lean', 'ErdosResearch.lean'))
for name in sorted({os.path.basename(x) for x in re.findall(r'`([\w/]+\.lean)`', NOTE)} - {'Challenge.lean'}):
    mod = rf'import ErdosResearch\.{name[:-5]}\b'
    says_default = re.search(rf'`(ErdosResearch/)?{re.escape(name)}`[^`|]*default', NOTE) is not None
    where = 'default' if re.search(mod, DEFAULT) else 'extra' if re.search(mod, EXTRA) else 'nowhere'
    check(where == ('default' if says_default else 'extra'), f'{name}: built by {where}, note says {"default" if says_default else "extra"}')


def declared(short):
    """Fully qualified names of the declarations called `short` in ErdosResearch/ (namespace stack only)."""
    out = []
    for f, s in SRC.items():
        if f == 'Challenge.lean':
            continue
        stack = []
        for line in s.splitlines():
            if m := re.match(r'(namespace|(?:\w+ )*section)\b\s*([\w.]*)', line):
                stack.append((m[1] == 'namespace', m[2]))
            elif re.match(r'end\b', line) and stack:
                stack.pop()
            elif m := re.match(r'(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected|noncomputable)\s+)*(?:theorem|lemma|def)\s+([\w.\']+)', line):
                if m[1].split('.')[-1] == short:
                    out.append('.'.join([n for is_ns, n in stack if is_ns] + [m[1]]))
    return out


names = []
for tok in sorted(set(re.findall(r"`([A-Za-z]\w*_[\w']+)`", NOTE)) - THIRD):
    d = declared(tok)
    if tok not in ('q_top',):
        check(len(d) >= 1, f'Lean name {tok}: {d}')
        names += d

# --- paths ----------------------------------------------------------------------------------------------------------
for p in sorted(set(re.findall(r'`(?:python3 -I )?((?:scripts|notes|deploy|paper)/[^`\s]*)', NOTE))):
    check(bool(glob.glob(p)), f'path {p}')

# --- figures --------------------------------------------------------------------------------------------------------
roots = {int(m[1]): (m[2], ast.literal_eval(m[3])) for l in open('notes/data/omega6-v2-roots.txt') if (m := re.match(r'(\d+) (DONE|CLOSED) \S+ (\{.*\})', l))}
top = 0  # the note counts the roots 3^1..3^top: finished without a gap, up to the closing root (a later root is not needed)
while top < 51 and top + 1 in roots and roots.get(top, ('DONE',))[0] == 'DONE':
    top += 1
closed = top >= 51 or (top > 0 and roots[top][0] == 'CLOSED')
used = [roots[e][1] for e in range(1, top + 1)]
check(all(r['nfail'] == 0 for r in used), f'roots 3^1..3^{top} finished, nfail 0; search {"CLOSED" if closed else "not closed yet"}'
      + (f'; not counted: {sorted(set(roots) - set(range(1, top + 1)))}' if len(roots) > top else ''))
check(not (closed and top < 51), 'the closing root, if any, is not below E* = 51')
total = grouped(sum(r['n'] for r in used))
check(total in NOTE and f'3^{top}`' in NOTE, f'nodes of the roots 3^1..3^{top}: {total}')
left = [f'line {i}' for i, l in enumerate(NOTE.splitlines(), 1) if '[CLOSED' in l or 'State on' in l]
if closed:
    check(not left, f'closed, so no placeholder may be left: {left}')
else:
    print(f'--  {len(left)} lines with placeholders or the "State on" line (to fill on the closing day): {left}')

led = re.findall(r'primitive non-deficient (\d+), weird (\d+), unknown (\d+)', open('notes/data/root-indep/K6-E1-chunks.txt').read())
s = [sum(int(x[i]) for x in led) for i in range(3)]
check(s[1:] == [0, 0] and grouped(s[0]) in NOTE, f'second program, root 3^1: {len(led)} units, {grouped(s[0])} numbers, weird {s[1]}, unknown {s[2]}')

k5 = [int(x) for x in re.findall(r'^E=\d+ count=(\d+)', open('notes/data/root-indep/K5-counts.txt').read(), re.M)]
check(sum(k5) == 3913172 and grouped(sum(k5)) in NOTE, f'second program, omega = 5, {len(k5)} roots: {grouped(sum(k5))} (published: 3 913 172)')

emax2 = sum(int(m[1]) for l in open('notes/data/omega6-emax2-chunks.txt') if l[0] != '#' and (m := re.search(r'\bDONE\s+(\d+)\s', l)))
check(f'{emax2 / 1e6:.1f} M' in NOTE, f'bounded exponents <= 2: {grouped(emax2)}')

# --- the sampled checkpoint lines of section 5.4 (session 258; before that the docstring promised this check, but it was missing) ---


def spot(*files):
    """(lines, too big, solved lines with a completion, completions, unknown + failures, deepest root with a completion)"""
    rows = []
    for f in files:
        for l in open(f'notes/data/ck-spotcheck-{f}.txt'):
            m = re.match(r'(OK|TOO_BIG) \d+ pp=(\d+) unknown=(\d+) fail=(\d+) \(\[\(3, (\d+)\)', l)
            assert m or not l.startswith(('OK ', 'TOO_BIG ')), l
            if m:
                rows.append((m[1], *map(int, m.groups()[1:])))
    hit = [r for r in rows if r[1]]
    return (len(rows), sum(r[0] == 'TOO_BIG' for r in rows), len(hit), sum(r[1] for r in rows), sum(r[2] + r[3] for r in rows), max(r[4] for r in hit))


rnd, strat = spot('s191', 's191-rest'), spot('s191-strat', 's209-strat', 'closed-a', 'closed-b')
solved = [x[0] - x[1] for x in (rnd, strat)]
hits = rnd[2] + strat[2]
for text in (f'{solved[0]} lines of a random sample of {rnd[0]} checkpoint lines (the other {rnd[1]} were too big)',
             f'stratified sample of {strat[0]} lines', f'{strat[1]} too big)', f'{grouped(rnd[3] + strat[3])} completions were checked',
             f'Only {hits} of the {sum(solved)} re-solved lines', f'only {strat[2]} of the {solved[1]} from the stratified sample ({strat[3]} completions, the deepest in root `3^{strat[5]}`)',
             f'For the other {sum(solved) - hits} lines'):
    check(text in NOTE and rnd[4] == strat[4] == 0, f'sampled lines: "{text}"')

# --- small exact computations ---------------------------------------------------------------------------------------
def rho(fac):
    return prod(F(p ** (e + 1) - 1, (p - 1) * p ** e) for p, e in fac)


def passes(n, bases):
    d, k = n - 1, 0
    while d % 2 == 0:
        d, k = d // 2, k + 1
    return all((x := pow(a, d, n)) in (1, n - 1) or any((x := x * x % n) == n - 1 for _ in range(k - 1)) for a in bases)


w = ((5, 5), (17, 7), (251, 1), (570407, 1), (3235871116301, 1))
lim = [F(4 * 3 ** t, 3 ** (t + 1) - 1) for t in (50, 51)]
check('5^5·17^7·251·570407·3235871116301' in NOTE and F(4, 3) < rho(w) < lim[0] and rho(w) >= lim[1]
      and all(q % d for q, _ in w[2:] for d in range(2, int(q ** .5) + 1)), 'E* witness: T = 50 fails, T = 51 works, its factors are prime')
check(prod(F(p, p - 1) for p in (5, 7, 11, 13, 17, 19)) == F(323323, 165888) and '323323/165888' in NOTE, 'product over 5..19')
psi12 = 318665857834031151167461  # least composite passing the 12 bases <= 37 (Sorenson-Webster 2017)
check(psi12 == 399165290221 * 798330580441 and passes(psi12, B12) and str(psi12) in NOTE, 'psi_12 is composite, passes the 12 bases, and is the bound in the note')

if '--axioms' in sys.argv:
    out = sys.argv[sys.argv.index('--axioms') + 1]
    with open(out, 'w', encoding='utf8') as fh:
        fh.write('import ErdosResearch\nimport ErdosResearchExtra\n' + ''.join(f'#print axioms {n}\n' for n in names))
    print(f'{len(names)} names -> {out}')
print(f'{len(bad)} problem(s)')
sys.exit(1 if bad else 0)
