#!/usr/bin/env python3
"""Erdős #470: EXACT (exhaustive) check of the closing exponent of the loop over the power of 3.

For m coprime to 6 with omega(m) = J, rho(m) = sigma(m)/m, and Delta(m) = 3 sigma(m) - 4 m > 0, let
E0(m) = least E with 3^E * m non-deficient (see notes/root-loop-3.md §2). Then
    E0(m) <= T  <=>  rho(m) not in (4/3, S_T),   S_T = 4*3^T / (3^(T+1) - 1)
(3^T (3 rho - 4) >= rho  <=>  rho >= S_T). This script decides, with no caps that could hide a case, whether
EVERY m with omega(m) = J has rho(m) outside the "bad window" (4/3, S_T), i.e. whether E* = sup E0 <= T.

Usage: python3 -I scripts/three_e0_exact.py J T [QCAP [CKFILE]]
  prints "J T True"  : proof (modulo bugs) that E0(m) <= T for every m (coprime to 6, omega = J)
  prints "J T False" : with the first failure; "exact" failures name a genuine m with E0(m) > T,
                       other failures ("window", "cap") only mean the search gave up (inconclusive).

Independent of scripts/odd_weird_family.py (no shared code, different predicate: no pseudoperfect test).
Method: DFS over primes 5 <= p1 < ... < pJ in increasing order, every prime with its exponent either exact or a
region "e >= e0", tracked as an interval [lo, hi] of the abundancy of the prefix (lo attained, hi a supremum).
  * prune: hi * prod_{i<j} (q0+2i)/(q0+2i-1) <= 4/3 (every completion has rho < 4/3: never bad), or
           lo >= S_T (every completion has rho > lo >= S_T: never bad).
  * last prime (j = 1): rho = a * x with x = sigma(q^e)/q^e in (1+1/q, q/(q-1)). Bad needs x in (r1, r2) with
    r1 = 4/(3 hi), r2 = S_T/lo. e = 1 needs 1/(r2-1) < q < 1/(r1-1); e >= 2 needs q < 1 + 1/(r1-1) and
    1/q < r2 - 1. So only the primes q in [1/(r2-1) - 1, 1 + 1/(r1-1)] are tested, each over all its exponents
    (x(e) increases: stop when lo x(e) >= S_T; a failure as soon as hi x(e) > 4/3 before that).
  * other levels: for each prime q, the region child (q, >= e) first; if it fails, the exact child (q, e) must
    hold and e increases (like the owf search).
Primality: deterministic Miller-Rabin (12 bases up to 37, exact below psi_12 = 3.18e23; s248: not 3.3e24, which is psi_13);
a composite accepted above that, or any odd number above 3.3e24, only adds work (never skips a prime).
"""
import sys, time
sys.setrecursionlimit(10000)

def isprime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    if n >= 3317044064679887385961981: return True  # not proven: treat as possible prime (only adds work)
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

FAIL = []
st = {"n": 0, "leaf": 0, "qtest": 0, "maxwin": 0}
# Rationals are kept as unreduced integer pairs (num, den) and compared by cross-multiplication.
# S_T = Sn/Sd; 4/3 is written out. ex = True iff the prefix is exact (lo = hi), so a failure names a real m.

def leaf(ln, ld, hn, hd, ex, q0, f):
    """every prime q >= q0 and e >= 1: rho in [lo x(e), hi x(e)] is outside (4/3, S)?"""
    st["leaf"] += 1
    if 3 * hn >= 4 * hd:
        FAIL.append(("exact" if ex else "region", "hi >= 4/3 at the last prime", f)); return False
    an = Sd * ln; ad = Sn * ld - Sd * ln      # 1/(r2-1), r2 = S/lo  (ad > 0 since lo < S)
    bn = 3 * hn; bd = 4 * hd - 3 * hn         # 1/(r1-1), r1 = 4/(3 hi)
    qa = max(q0, an // ad - 1); qb = bn // bd + 2
    if qa % 2 == 0: qa += 1
    if (qb - qa) // 2 > QCAP:
        FAIL.append(("window", "too many q", f, qa, qb)); return False
    st["maxwin"] = max(st["maxwin"], qb - qa)
    for q in range(qa, qb + 1, 2):
        if q % 3 == 0 or not isprime(q): continue
        st["qtest"] += 1
        if 3 * hn * q <= 4 * hd * (q - 1): continue    # hi q/(q-1) <= 4/3: every exponent fine
        e = 1; pe = q
        while True:
            xn = (pe * q - 1); xd = (q - 1) * pe          # x(e) = sigma(q^e)/q^e
            if ln * xn * Sd >= Sn * ld * xd: break        # lo x(e) >= S: this and all larger e fine
            if 3 * hn * xn > 4 * hd * xd:
                FAIL.append(("exact" if ex else "region", f + [(q, e)], (ln * xn) / (ld * xd))); return False
            e += 1; pe *= q
            if e > 100000: FAIL.append(("cap", "exponent", f, q)); return False
    return True

def node(ln, ld, hn, hd, ex, j, q0, f):
    if CK is None or len(f) > 2 or not f: return node1(ln, ld, hn, hd, ex, j, q0, f)
    key = repr(f)
    if key in DONE: st["skip"] += 1; return True
    r = node1(ln, ld, hn, hd, ex, j, q0, f)
    if r: DONE.add(key); CK.write(key + "\n"); CK.flush()
    return r

def node1(ln, ld, hn, hd, ex, j, q0, f):
    st["n"] += 1
    if st["n"] % 100000 == 0:
        print("progress", st, round(time.time() - t0), f, file=sys.stderr, flush=True)
    if ln * Sd >= Sn * ld: return True                 # lo >= S
    if 3 * hn >= 4 * hd:  # large primes put rho in the bad window (exact) or the region must be split
        FAIL.append(("exact" if ex else "region", "prefix already >= 4/3", f, ln / ld)); return False
    if j == 1:
        un = 3 * hn * q0; ud = 4 * hd * (q0 - 1)
        if un <= ud: return True
        return leaf(ln, ld, hn, hd, ex, q0, f)
    q = q0
    while True:
        un = 3 * hn; ud = 4 * hd
        for i in range(j): un *= q + 2 * i; ud *= q + 2 * i - 1
        if un <= ud: return True                       # hi * prod (q+2i)/(q+2i-1) <= 4/3
        if q % 3 != 0 and isprime(q):
            e = 1; pe = q
            while True:
                xn = pe * q - 1; xd = (q - 1) * pe
                if node(ln * xn, ld * xd, hn * q, hd * (q - 1), False, j - 1, q + 2, f + [(q, "%d+" % e)]): break
                FAIL.clear()  # region failure is not final: split
                if not node(ln * xn, ld * xd, hn * xn, hd * xd, ex, j - 1, q + 2, f + [(q, e)]): return False
                e += 1; pe *= q
                if e > ECAP: FAIL.append(("cap", "exponent", f, q)); return False
        q += 2

J = int(sys.argv[1]); T = int(sys.argv[2]); QCAP = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 12  # a wide window hits a bad prime within a few steps
ECAP = 400
Sn = 4 * 3 ** T; Sd = 3 ** (T + 1) - 1
# optional checkpoint (argv[4]): every True subtree of depth <= 2 (repr of its prefix f) is appended and skipped on restart.
# A checkpoint is only valid for the same J and T: name it after them.
st["skip"] = 0; DONE = set(); CK = None
if len(sys.argv) > 4:
    try: DONE = set(l.strip() for l in open(sys.argv[4]) if l.strip())
    except FileNotFoundError: pass
    CK = open(sys.argv[4], "a")
t0 = time.time()
ok = node(1, 1, 1, 1, True, J, 5, [])
print(J, T, ok, st, round(time.time() - t0, 1), flush=True)
for x in FAIL[:5]: print(x)
