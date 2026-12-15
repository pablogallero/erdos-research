# Non-vacuity + sanity check for Lean `KawaneMultiRay.symInterval_rays` (session 210).
# For N = q1^e1 q2^e2 u < LIMIT (q1 < q2 the two smallest prime factors of N), take K = min(q1^e1, q2^e2) and the smallest A >= 1
# such that the proper divisors < K have every sum in [A, S_K - A]. Check the hypotheses `Dense K A N`, `Bridge A q1 N` and
# `Bridge A q2 N` (HighPow for both comes from K <= q_i^e_i). When they hold, brute-force that the subset sums of the proper
# divisors of q1^a q2^b N cover [A, s - A] for all 0 <= a, b <= KMAX (both rays at once: the Lean conclusion), and count.
# N runs over all integers (the lemma has no parity hypothesis; odd N alone gives few two-ray instances at this size).
# Usage: python3 -I scripts/kawane_v3_check/multiray_instances.py LIMIT KMAX [odd]
# Exit 0: at least one instance and no mismatch; 2 otherwise.
import sys


def divisors(n):
    r = [d for d in range(1, int(n ** .5) + 1) if n % d == 0]
    return sorted(set(r + [n // d for d in r]))


def sums_bits(xs):
    b = 1
    for x in xs:
        b |= b << x
    return b


def core_A(xs):
    S = sum(xs)
    b = sums_bits(xs)
    for A in range(1, S // 2 + 2):
        if all((b >> x) & 1 for x in range(A, S - A + 1)):
            return A
    return None


def interval_ok(xs, A):
    S = sum(xs)
    if S - 2 * A + 1 <= 0:
        return True
    b = sums_bits(xs)
    mask = ((1 << (S - 2 * A + 1)) - 1) << A
    return b & mask == mask


def factor(n):
    f = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            f.append((p, e))
        p += 1
    if n > 1:
        f.append((n, 1))
    return f


LIMIT = int(sys.argv[1])
KMAX = int(sys.argv[2])
odd = len(sys.argv) > 3 and sys.argv[3] == 'odd'
inst = bad = nontriv = 0
for N in range(6, LIMIT):
    if odd and N % 2 == 0:
        continue
    f = factor(N)
    if len(f) < 2:
        continue
    (q1, e1), (q2, e2) = f[0], f[1]
    K = min(q1 ** e1, q2 ** e2)
    pd = divisors(N)[:-1]
    small = [d for d in pd if d < K]
    if not small:
        continue
    A = core_A(small)
    if A is None:
        continue
    dense = all(d + 2 * A <= sum(w for w in pd if w < d) + 1 for d in pd if d >= K)
    if not dense:
        continue
    bridges = all(N + 2 * A <= sum(w for w in divisors(q * N)[:-1] if w < N) + 1 for q in (q1, q2))
    if not bridges:
        continue
    inst += 1
    nontriv += A >= 2
    for a in range(KMAX + 1):
        for b in range(KMAX + 1):
            if not interval_ok(divisors(q1 ** a * q2 ** b * N)[:-1], A):
                bad += 1
                print("MISMATCH", N, q1, q2, K, A, a, b, flush=True)
    if inst <= 3 or (A >= 2 and nontriv <= 5):
        print("instance N", N, "=", f, "rays", q1, q2, "K", K, "A", A, flush=True)
print("instances", inst, "with A >= 2:", nontriv, "mismatches", bad, "N <", LIMIT, "a, b <=", KMAX, "odd only" if odd else "all N")
sys.exit(0 if inst and not bad else 2)
