#!/usr/bin/env python3
"""Session 256: positive control of the second program.  Does enum_root.py find the weird numbers that exist?

In the odd case every program of this repository answers "none".  With base 2 the same code (same enumeration, same witness search)
must list exactly the primitive weird numbers n = 2^E * (odd part) with omega(n) = K: a primitive non-deficient number that is weird
has only deficient proper divisors, and a weird number with no weird proper divisor has no non-deficient proper divisor (that divisor
would be pseudoperfect, and then so would n).  This script runs 14 such roots and compares them with published lists.

Published data (OEIS, read on 2026-12-23 from github.com/oeis/oeisdata; OEIS content is CC BY-SA 4.0):
  A258333  number of weird numbers 2^k*p*q for k = 1, 2, ... (Hasler; from Amato, Hasler, Melfi, Parton)
  A002975  primitive weird numbers, all terms up to the last one listed
  A258883  primitive weird numbers 2^k*p*q*r with p < q < r, all terms up to the last one listed
  A273815  primitive weird numbers whose odd part is not squarefree, all terms up to the last one listed
Checks for each root (K, E):
  1. nothing is UNKNOWN, and every number reported weird has the stated omega and power of 2;
  2. K = 3: the number of weird numbers with squarefree odd part is A258333(E);
  3. up to the last listed term, the weird numbers found are exactly the listed ones of that shape, for each of the other three lists.

Usage: python3 -I scripts/root_indep/weird_control.py [K:E ...] [--upper --refine]     (default: all 14 roots, about 2 minutes)
  Options starting with -- are passed on to enum_root.py (the omega = 5 counts were made with --upper --refine).
Exit code: 0 = everything as published, 1 = a difference (printed).
"""
import os
import re
import subprocess
import sys

A258333 = (1, 1, 5, 3, 10, 23, 29, 53, 115)
A002975 = (70, 836, 4030, 5830, 7192, 7912, 9272, 10792, 17272, 45356, 73616, 83312, 91388, 113072, 243892, 254012, 338572, 343876,
           388076, 519712, 539744, 555616, 682592, 786208, 1188256, 1229152, 1713592, 1901728, 2081824, 2189024, 3963968, 4128448)
A258883 = (4030, 5830, 45356, 91388, 243892, 254012, 338572, 343876, 388076, 1713592, 8812312, 9928792, 11339816, 11547352, 15126992,
           17999992, 29581424, 38546576, 74899952, 85389368, 89283592, 95327216, 141659096, 146764264, 162079768, 173482552, 569494624,
           632874016)
A273815 = (1550860550, 2319548096, 66072609790, 114141404156, 232374697216)
ROOTS = [(3, e) for e in range(1, 10)] + [(4, e) for e in range(1, 5)] + [(5, 1)]


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def shape(n):
    f = factor(n)
    return len(f), f.get(2, 0), all(a == 1 for p, a in f.items() if p > 2)


def main():
    enum = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'enum_root.py')
    options = [a for a in sys.argv[1:] if a.startswith('--')]
    roots = [tuple(int(x) for x in a.split(':')) for a in sys.argv[1:] if not a.startswith('--')] or ROOTS
    problems, tested, found = [], 0, 0
    for k, e in roots:
        run = subprocess.run([sys.executable, '-I', enum, str(k), str(e), '--base=2', '--list', *options], capture_output=True, text=True)
        m = re.search(r'^K=.*primitive non-deficient (\d+), weird (\d+).*?, unknown (\d+)', run.stdout, re.M)
        weird = {int(x) for x in re.findall(r'^(\d+) WEIRD ', run.stdout, re.M)}
        bad = []
        if m is None or run.returncode != 1 or m[3] != '0' or int(m[2]) != len(weird):
            bad.append(f'unexpected end of the run: exit {run.returncode}, {m and m[0][:120]}, {run.stderr[-200:]}')
        sh = {n: shape(n) for n in weird}
        bad += [f'{n} is not of this shape' for n in weird if sh[n][:2] != (k, e)]
        if k == 3:
            c = sum(sq for _, _, sq in sh.values())
            if e > len(A258333) or c != A258333[e - 1]:
                bad.append(f'{c} weird numbers 2^{e}*p*q, A258333 says {A258333[e - 1] if e <= len(A258333) else "(not in this file)"}')
        for name, terms, applies in (('A002975', A002975, True), ('A258883', A258883, k == 4), ('A273815', A273815, True)):
            want = {n for n in terms if shape(n)[:2] == (k, e)}
            got = {n for n in weird if n <= terms[-1] and (name == 'A002975' or sh[n][2] == (name == 'A258883'))}
            if applies and want != got:
                bad.append(f'{name}: missing {sorted(want - got)}, not listed {sorted(got - want)}')
        tested += int(m[1]) if m else 0
        found += len(weird)
        print(f'{"BAD" if bad else "ok "} omega = {k}, 2^{e}: {m and m[1]} primitive non-deficient, {len(weird)} weird' + ''.join(f'\n      {b}' for b in bad), flush=True)
        problems += bad
    print(f'{len(roots)} roots, {tested} primitive non-deficient numbers, {found} weird; {len(problems)} problem(s)')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
