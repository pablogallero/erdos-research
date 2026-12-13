#!/usr/bin/env python3
"""Session 194: re-check, independently of the cone run, that every 'W' line of a witness file (plain or .gz) is a
pseudoperfect, non-deficient odd number (explicit subset of proper divisors, re-summed). Chunkable:
  verify_witnesses.py FILE START END [BUDGET]   -> checks W lines START..END-1 (0-based), prints one summary line
Exit 0 iff all checked lines are OK. Used because cone_check.py --resume --trust-ckpt skips this check on load."""
import gzip
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cone_check  # noqa: E402
from cone_check import witness, sigma, value  # noqa: E402

if os.environ.get('DIVCAP'):  # session 196: lower divisor cap (meet-in-the-middle fallback) to bound memory
    cone_check.DIVCAP = int(float(os.environ['DIVCAP']))


def main():
    f, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 6
    op = gzip.open if f.endswith('.gz') else open
    with op(f, 'rt') as h:
        ws = [ln for ln in h if ln.startswith('W ')]
    ok = bad = 0
    for i in range(a, min(b, len(ws))):
        w = {int(t.split('^')[0]): int(t.split('^')[1]) for t in ws[i].split()[1:]}
        S = sorted(w)
        n = value(S, w)
        r = witness(S, w, budget) if sigma(S, w) >= 2 * n and n % 2 == 1 else None
        if r is None or r == 'UNKNOWN':
            bad += 1
            print('BAD', i, ws[i].strip(), r, flush=True)
        else:
            ok += 1
    print(f"verify {f} lines {a}..{min(b, len(ws))} of {len(ws)}: ok={ok} bad={bad}", flush=True)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
