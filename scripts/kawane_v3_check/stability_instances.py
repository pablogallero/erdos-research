# Non-vacuity + sanity check for Lean `KawaneStability.symInterval_pow_mul'` (session 187).
# For odd N = p^e u (p an odd prime, e >= 1, p !| u), N < LIMIT, take K = p^e and the smallest A >= 1 such that the proper
# divisors < K have every sum in [A, S_K - A]. Check the hypotheses `Dense K A N` and `Bridge A p N`; when they hold,
# brute-force that the subset sums of the proper divisors of p^k N cover [A, s(p^k N) - A] for k = 0..KMAX (the Lean
# conclusion), and count. Usage: python3 -I stability_instances.py 20000 2
import sys

def divisors(n):
    r = [d for d in range(1, int(n**.5) + 1) if n % d == 0]
    return sorted(set(r + [n // d for d in r]))

def sums_bits(xs):
    b = 1
    for x in xs:
        b |= b << x
    return b

def core_A(xs):
    """Smallest A >= 1 with [A, S - A] covered by subset sums of xs (S = sum xs); None if none."""
    S = sum(xs); b = sums_bits(xs)
    for A in range(1, S // 2 + 2):
        if all((b >> x) & 1 for x in range(A, S - A + 1)):
            return A
    return None

def interval_ok(xs, A):
    S = sum(xs); b = sums_bits(xs)
    return all((b >> x) & 1 for x in range(A, S - A + 1))

def smallest_prime_factor(n):
    p = 3
    while p * p <= n:
        if n % p == 0:
            return p
        p += 2
    return n

LIMIT = int(sys.argv[1]); KMAX = int(sys.argv[2])
inst = bad = 0
for N in range(3, LIMIT, 2):
    p = smallest_prime_factor(N)
    e = 0; u = N
    while u % p == 0:
        u //= p; e += 1
    K = p ** e
    pd = divisors(N)[:-1]
    small = [d for d in pd if d < K]
    if not small:
        continue
    A = core_A(small)
    if A is None:
        continue
    dense = all(d + 2 * A <= sum(w for w in pd if w < d) + 1 for d in pd if d >= K)
    bridge = N + 2 * A <= sum(w for w in divisors(p * N)[:-1] if w < N) + 1
    if not (dense and bridge):
        continue
    inst += 1
    for k in range(KMAX + 1):
        if not interval_ok(divisors(p ** k * N)[:-1], A):
            bad += 1
            print("MISMATCH", N, p, e, K, A, k, flush=True)
    if inst <= 5:
        print("instance N", N, "=", p, "^", e, "*", u, "K", K, "A", A, flush=True)
print("instances", inst, "mismatches", bad, "N <", LIMIT, "k <=", KMAX)
