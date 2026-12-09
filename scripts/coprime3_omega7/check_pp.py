#!/usr/bin/env python3
"""Exact stage of the 3 ∤ n, ω = 7 check (session 176).

Reads the candidate exponent vectors written by enum.c (a float superset), keeps those that are
exactly abundant with every n/p_i deficient (or a_i = 1, where n/p_i has ω ≤ 6 and 3 ∤ n/p_i,
hence deficient by ErdosResearch/OddWeirdCoprimeThree.lean), and proves each one pseudoperfect:
n is pseudoperfect iff the excess e = σ(n) − 2n is a sum of distinct proper divisors (the complement
then sums to n). It writes one witness line per number.
Usage: check_pp.py OUT_WITNESSES cand_23.txt cand_29.txt cand_31.txt cand_37.txt
(the last prime of each tuple is taken from the file name suffix).
"""
import sys

def sig(p, a): return (p ** (a + 1) - 1) // (p - 1)

def divisors(ps, es):
    ds = [1]
    for p, e in zip(ps, es):
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds

def subset(target, ds):
    ds = sorted((d for d in ds if d <= target), reverse=True)
    r, w = target, []
    for d in ds:                      # greedy first
        if d <= r: r -= d; w.append(d)
    if r == 0: return w
    suf = [0] * (len(ds) + 1)
    for i in range(len(ds) - 1, -1, -1): suf[i] = suf[i + 1] + ds[i]
    stack, steps = [(0, target, ())], 0
    while stack:                      # exhaustive DFS (bounded)
        i, r, path = stack.pop(); steps += 1
        if steps > 3_000_000: return 'TIMEOUT'
        if r == 0: return list(path)
        if i == len(ds) or suf[i] < r: continue
        stack.append((i + 1, r, path))
        if ds[i] <= r: stack.append((i + 1, r - ds[i], path + (ds[i],)))
    return None

def main():
    out, files = sys.argv[1], sys.argv[2:]
    total, bad, lines = 0, 0, []
    for f in files:
        t = int(f.rsplit('_', 1)[-1].split('.')[0]); ps = [5, 7, 11, 13, 17, 19, t]
        count = 0
        for es in sorted(set(tuple(map(int, l.split())) for l in open(f) if l.strip())):
            n = s = 1
            for p, e in zip(ps, es): n *= p ** e; s *= sig(p, e)
            if s <= 2 * n: continue
            if not all(es[i] == 1 or (s // sig(ps[i], es[i])) * sig(ps[i], es[i] - 1) < 2 * (n // ps[i])
                       for i in range(7)): continue
            e = s - 2 * n
            w = subset(e, [d for d in divisors(ps, es) if d < n])
            if not isinstance(w, list):
                bad += 1; print("NOT SHOWN PSEUDOPERFECT", ps, es, w)
            else:
                assert sum(w) == e and len(set(w)) == len(w) and all(n % d == 0 and d < n for d in w)
            lines.append(f"{' '.join(map(str, ps))} | {' '.join(map(str, es))} | excess={e} | excess_as_divisors={sorted(w) if isinstance(w, list) else w}")
            count += 1
        print(f"tuple ...,{t}: {count} primitive abundant")
        total += count
    with open(out, 'w') as o:
        o.write("# 3∤n, ω=7 odd primitive abundant numbers: primes | exponents | σ(n)-2n | distinct proper divisors summing to σ(n)-2n\n")
        o.write("\n".join(lines) + "\n")
    print("total", total, "not shown pseudoperfect", bad)
    sys.exit(1 if bad else 0)

main()
