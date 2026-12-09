#!/usr/bin/env python3
"""Brute-force test of Kawane v3's *core inheritance* step (risk (b) in notes/kawane-v3-review.md).

Claim used by the verifier (process_depth5, verify_part1_opan6_full.cpp ~l.1319-1341): if the proper
divisors of m4 have interval core (A, gmax, low_holes) and a prime p5 > P(m4) satisfies
    gmax * p5 <= s(m4) - 2A + 1   and   s(m4) * p5 + 1 >= D(m4) + 2A,
then for m5 = m4 * p5^e5 (any e5 >= 1) the subset sums of the proper divisors of m5
    (i)  cover every integer in [A, s(m5) - A], and
    (ii) every integer in [1, A-1] outside low_holes is a subset sum.
We recompute (A, gmax, low_holes) for m4 OURSELVES (not from their file), using the same definition
as their compute_direct_propcore, and test the claim on all small m4 with an exact bitset DP.
The core definition (their l.465-525): smallest divisor prefix d_1..d_i such that, with H = the holes of
the prefix's subset sums in [1, S_i/2], A = max(H)+1, 2A <= S_i, and d_j + 2A <= pref_j + 1 for all j > i,
and d_{i+1} >= A.

Usage: python3 -I inherit_check.py [MAX_SUM] [control|normal] [PRIME_LIMIT]
"""
import sys
from itertools import product

MAX_SUM = int(sys.argv[1]) if len(sys.argv) > 1 else 3_000_000
# "control": test only primes p5 that VIOLATE gmax*p5 <= s-2A+1 (failures are expected there)
CONTROL = len(sys.argv) > 2 and sys.argv[2] == "control"
PRIMES = [p for p in range(3, int(sys.argv[3]) if len(sys.argv) > 3 else 400) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def divisors(fac):
    ds = [1]
    for p, e in fac:
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return sorted(ds)


def sigma(fac):
    r = 1
    for p, e in fac:
        r *= (p ** (e + 1) - 1) // (p - 1)
    return r


def subset_bits(ds):
    b = 1
    for d in ds:
        b |= b << d
    return b


def core(fac):
    """Their PropCore definition (dp_cap ignored: we only use small m)."""
    ds = divisors(fac)[:-1]  # proper divisors
    pref = [0]
    for d in ds:
        pref.append(pref[-1] + d)
    bits = 1
    for i, d in enumerate(ds):
        bits |= bits << d
        cur = pref[i + 1]
        half = cur // 2
        lh = 0
        for s in range(half, 0, -1):
            if not (bits >> s) & 1:
                lh = s
                break
        A = lh + 1 if lh else 0
        if 2 * A > cur:
            continue
        if all(ds[j] + 2 * A <= pref[j] + 1 for j in range(i + 1, len(ds))):
            if i + 1 < len(ds) and ds[i + 1] < A:
                continue
            prev, gmax, holes = 0, 1, []
            for s in range(1, A + 1):
                if (bits >> s) & 1:
                    gmax = max(gmax, s - prev)
                    prev = s
                elif s < A:
                    holes.append(s)
            return A, gmax, holes
    return None


def main():
    tested = fails = m4s = 0
    # all 4-prime odd m4 with small exponents, deficient, small sigma
    for ps in __import__("itertools").combinations([p for p in PRIMES if p < 40], 4):
        for es in product(range(1, 4), repeat=4):
            fac = list(zip(ps, es))
            m = 1
            for p, e in fac:
                m *= p ** e
            sg = sigma(fac)
            if sg >= 2 * m or sg * 40 > MAX_SUM:
                continue
            c = core(fac)
            if c is None:
                continue
            A, gmax, holes = c
            s4, D4 = sg - m, 2 * m - sg
            m4s += 1
            for p5 in PRIMES:
                if p5 <= ps[-1]:
                    continue
                cond = gmax * p5 <= s4 - 2 * A + 1 and s4 * p5 + 1 >= D4 + 2 * A
                if cond == CONTROL:
                    continue
                for e5 in (1, 2):
                    fac5 = fac + [(p5, e5)]
                    sg5 = sigma(fac5)
                    if sg5 > MAX_SUM:
                        break
                    m5 = m * p5 ** e5
                    ds5 = divisors(fac5)[:-1]
                    b = subset_bits(ds5)
                    s5 = sg5 - m5
                    full = (1 << (s5 - 2 * A + 1)) - 1
                    ok = ((b >> A) & full) == full if s5 >= 2 * A else True
                    hs = set(holes)
                    ok2 = all((b >> h) & 1 for h in range(1, A) if h not in hs)
                    tested += 1
                    if not (ok and ok2):
                        fails += 1
                        if fails <= 10:
                            print("FAIL", fac5, "A", A, "gmax", gmax, "n_holes", len(holes), ok, ok2)
    print(f"m4 with core: {m4s}; (m4, p5, e5) tested: {tested}; failures: {fails}")
    print("RESULT:", "OK" if fails == 0 else "COUNTEREXAMPLE")


if __name__ == "__main__":
    main()
