#!/usr/bin/env python3
"""Build a stratified input for `spotcheck.py relist` (session 210; recipe of session 209).

For each root exponent k (in the order given), take every checkpoint line whose prefix starts with (3, k) and whose
j (number of further primes, 4th field) is >= JMIN. Draw NPER of them with ONE random.Random(SEED) shared across
the roots in order, and write them in the `relist` format ("TOO_BIG 0 <line>"; `relist` only reads the part from
"([" on). The header records the per-root candidate counts so that the draw can be repeated.

Usage: python3 -I scripts/ck_spotcheck/make_strat_input.py SEED NPER JMIN OUT.txt K1,K2,... CK.gz [CK.gz ...]
  e.g. CLOSED day: ... 210 8 3 notes/data/ck-spotcheck-closed-in.txt 44,45,46,47,48,49,50,51 notes/data/omega6-v2*.ck.gz
  (the glob must include part 1, `omega6-v2.ck.gz`, which has no hyphen).
Exit 0 on success, 2 if a root has fewer than NPER candidates (then it writes all of them and says so).
"""
import ast
import gzip
import random
import sys


def main():
    if len(sys.argv) < 7:
        print(__doc__)
        sys.exit(2)
    seed, nper, jmin = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    out = sys.argv[4]
    roots = [int(x) for x in sys.argv[5].split(',')]
    files = sys.argv[6:]
    by_root = {k: [] for k in roots}
    total = 0
    for fn in files:
        with gzip.open(fn, 'rt') as fh:
            for raw in fh:
                l = raw.strip()
                if not l:
                    continue
                total += 1
                f, un, ud, j, q0 = ast.literal_eval(l)
                if f and f[0][0] == 3 and f[0][1] in by_root and j >= jmin:
                    by_root[f[0][1]].append(l)
    rng = random.Random(seed)
    short = False
    picked = []
    for k in roots:
        cands = by_root[k]
        if len(cands) < nper:
            short = True
            picked.append((k, list(cands)))
        else:
            picked.append((k, rng.sample(cands, nper)))
    with open(out, 'w') as fo:
        fo.write('# Stratified spot-check input for `spotcheck.py relist` (make_strat_input.py): seed %d, %d lines per root, j >= %d,\n'
                 % (seed, nper, jmin))
        fo.write('#   over %d checkpoint lines in %d files; candidates per root below.\n' % (total, len(files)))
        for k in roots:
            fo.write('# %d %d\n' % (k, len(by_root[k])))
        for k, ls in picked:
            for l in ls:
                fo.write('TOO_BIG 0 %s\n' % l)
    print('wrote', out, 'roots', roots, 'candidates', [len(by_root[k]) for k in roots], 'total lines', total)
    sys.exit(2 if short else 0)


if __name__ == '__main__':
    main()
