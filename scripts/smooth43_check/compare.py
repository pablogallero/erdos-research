#!/usr/bin/env python3
"""Compare our witness list (cone_check.py P --list) with the witnesses of their certificate cert_pP_tighten.json.
The JSON is read as data only. For each of THEIR witnesses we also re-check, with our own arithmetic, that n = prod p^e,
sigma(n) and A = sigma - 2n are as stated, and that their subset is made of distinct proper divisors summing to A.
Usage: python3 -I compare.py OURS.txt CERT.json
"""
import json
import sys


def main():
    ours_f, cert_f = sys.argv[1], sys.argv[2]
    ours = set()
    head = None
    for line in open(ours_f):
        if line.startswith('W '):
            ours.add(line[2:].strip())
        elif line.startswith('P='):
            head = line.strip()
    d = json.load(open(cert_f))
    theirs = set()
    bad = 0
    for w in d['witnesses']:
        ex = sorted((int(p), int(a)) for p, a in w['exps'].items())
        theirs.add(' '.join(f'{p}^{a}' for p, a in ex))
        n, s = 1, 1
        for p, a in ex:
            n *= p ** a
            s *= (p ** (a + 1) - 1) // (p - 1)
        A = s - 2 * n
        sub = [int(x) for x in w['subset_witness']]
        ok = (str(n) == w['n'] and str(s) == w['sigma'] and str(A) == w['A'] and A >= 0
              and len(set(sub)) == len(sub) and sum(sub) == A and all(n % x == 0 and 0 < x < n for x in sub))
        bad += not ok
    print(head)
    print(f"theirs={len(theirs)} ours={len(ours)} common={len(theirs & ours)} "
          f"only_theirs={len(theirs - ours)} only_ours={len(ours - theirs)} their_witness_errors={bad}")
    print('their summary:', d['summary'])
    for x in sorted(theirs - ours)[:5]:
        print('only theirs:', x)
    for x in sorted(ours - theirs)[:5]:
        print('only ours:', x)


if __name__ == '__main__':
    main()
