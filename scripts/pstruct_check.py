#!/usr/bin/env python3
"""Session 156: empirical check of the P-description used by scripts/odd_weird_family.py (draft §3, Lemmas B and C).
Loads the script's own functions (without running its search) with a small C, then for many odd M = prod p^e:
  1. inP(x) == (x is a subset sum of the proper divisors of M) for every x in [-1, s+1]   (Lemma C);
  2. pp_Mq(q) == brute-force criterion of Lemma B, for primes q above every prime of M      (soundness and completeness);
  3. every prime q in [q0, qtop] OUTSIDE the three windows satisfies Lemma B with a = 0    (the window shortcut).
Run: python3 -I scripts/pstruct_check.py   (expected last line: "... mismatches 0").
Limits (session 257): in 2 the right answer is always "yes" (M is odd and there is no small odd weird number), and 3 recomputes the
windows here instead of asking family().  scripts/owf_control/weird_control.py tests both with cases where the answer is "no"."""
import itertools, os, sys
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "odd_weird_family.py")).read()
src = src.split("k=int(sys.argv[1])")[0].replace("SIEVE_N=1<<24", "SIEVE_N=1<<16")
bad = tested = compressed = outside = 0
for Cv in (16, 64, 256):
    g = {"__name__": "owf_lib"}
    exec(compile(src.replace("C=1<<15", "C=%d" % Cv), "odd_weird_family.py", "exec"), g)
    primes = [3, 5, 7, 11, 13, 17, 19, 23]
    for r in (1, 2, 3):
        for ps_ in itertools.combinations(primes, r):
            for es in itertools.product((1, 2, 3), repeat=r):
                f = list(zip(ps_, es)); M = 1
                for p, e in f: M *= p ** e
                if M > 60000: continue
                ds = g["divisors"](f); sigma = sum(ds); s = sigma - M
                SS = 1
                for d in ds[:-1]: SS |= SS << d
                inSS = lambda x: 0 <= x <= s and (SS >> x) & 1 == 1
                P = g["Pstruct0"](f, M, sigma)
                if P is None: continue
                if P[1] is not None: compressed += 1
                for x in range(-1, s + 2):
                    tested += 1
                    if g["inP"](x, P) != inSS(x): bad += 1; print("inP mismatch", Cv, f, x)
                D = 2 * M - sigma
                if D <= 0: continue
                qtop = sigma // D; q0 = max(p for p, _ in f) + 2
                Pl = [x for x in range(s + 1) if inSS(x)]
                crit = lambda q: any(inSS((D + a) * q) or inSS((D + a) * q - M) for a in Pl)
                for q in range(q0, min(qtop, 3000) + 1):
                    if not g["isprime"](q): continue
                    tested += 1
                    if g["pp_Mq"](q, M, D, P) != crit(q): bad += 1; print("pp_Mq mismatch", Cv, f, q)
                    if P[1] is not None:
                        L = Cv
                        wins = [(q0, min(qtop, L // D + 1)), ((s - L) // D, (M + L) // D + 1), ((sigma - L) // D, qtop)]
                        if not any(lo <= q <= hi for lo, hi in wins):
                            tested += 1; outside += 1
                            if not (inSS(D * q) or inSS(D * q - M)): bad += 1; print("window gap", Cv, f, q)
print("compressed descriptions", compressed, "q outside windows", outside, "tested", tested, "mismatches", bad)
