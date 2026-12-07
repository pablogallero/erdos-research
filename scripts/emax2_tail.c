/* emax2_tail.c (session 160): C port of the last two levels of scripts/bounded_exp_omega6_check.py (K = 6, EMAX = 2)
 * for ONE fixed 4-prime prefix, for chunks too big for Python (3^2*7^2*11^2*13^2: ~7e7 leaves).
 * Usage: emax2_tail p1^e1 p2^e2 p3^e3 p4^e4      (primes increasing, e in {1,2})
 * Enumerates p5 > p4, q6 > p5 (prime, exponents 1..2) exactly as the Python script does (prefix abundancy < 2 at every
 * proper level, p5 loop stops when A4*(q/(q-1))^2 <= 2, leaf = non-deficient and primitive, all re-checked exactly in
 * 128-bit integers) and shows pseudoperfection by an explicit witness (pruned DFS, re-checked by summation).
 * Leaves without a witness within the DFS budget are printed as NOWITNESS (to be decided by the Python bitset), never counted as pp.
 * Build: gcc -O2 -o /tmp/emax2_tail scripts/emax2_tail.c          Calibrated against the Python script (see ledger). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;

static int P[6], Ex[6];
static u64 found, perfect, pp, nowit, maxq;

static u64 ipow(u64 p, int e) { u64 r = 1; while (e--) r *= p; return r; }
static u128 sig(u64 p, int e) { u128 s = 1, t = 1; for (int i = 0; i < e; i++) { t *= p; s += t; } return s; }
static int isprime_small(u64 n) { if (n < 2) return 0; for (u64 d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }

/* witness DFS */
static u128 ds[1024]; static int nd; static u128 suf[1025]; static long budget; static u128 ch[1024]; static int nch;
static int go(int i, u128 t) {
    if (t == 0) return 1;
    if (--budget < 0 || i == nd || suf[i] < t) return 0;
    for (int k = i; k < nd; k++) {
        if (ds[k] > t) continue;
        if (suf[k] < t || budget < 0) return 0;
        ch[nch++] = ds[k];
        if (go(k + 1, t - ds[k])) return 1;
        nch--;
    }
    return 0;
}
static int cmpd(const void *a, const void *b) { u128 x = *(const u128 *)a, y = *(const u128 *)b; return x < y ? 1 : x > y ? -1 : 0; }

static void leaf(void) {
    u128 n = 1, s = 1;
    for (int i = 0; i < 6; i++) { n *= ipow(P[i], Ex[i]); s *= sig(P[i], Ex[i]); }
    if (s < 2 * n) return;
    for (int i = 0; i < 6; i++) {  /* primitive: lowering any exponent by 1 gives a deficient number */
        u128 m = 1, t = 1;
        for (int k = 0; k < 6; k++) { int f = Ex[k] - (k == i); m *= ipow(P[k], f); t *= sig(P[k], f); }
        if (t >= 2 * m) return;
    }
    found++;
    if ((u64)P[5] > maxq) maxq = P[5];
    u128 E = s - 2 * n;
    if (E == 0) { perfect++; printf("PERFECT"); for (int i = 0; i < 6; i++) printf(" %d^%d", P[i], Ex[i]); printf("\n"); pp++; return; }
    nd = 0; u128 dl[1024]; int c = 1; dl[0] = 1;
    for (int i = 0; i < 6; i++) { int c0 = c; u128 pw = 1; for (int e = 1; e <= Ex[i]; e++) { pw *= P[i]; for (int j = 0; j < c0; j++) dl[c++] = dl[j] * pw; } }
    for (int j = 0; j < c; j++) if (dl[j] < n && dl[j] <= E) ds[nd++] = dl[j];
    qsort(ds, nd, sizeof(u128), cmpd);
    suf[nd] = 0; for (int i = nd - 1; i >= 0; i--) suf[i] = suf[i + 1] + ds[i];
    budget = 200000; nch = 0;
    if (go(0, E)) {  /* re-check the witness: distinct proper divisors of n summing to E */
        u128 sum = 0;
        for (int i = 0; i < nch; i++) { if (n % ch[i] || ch[i] >= n || (i && ch[i] >= ch[i - 1])) { fprintf(stderr, "bad witness\n"); exit(4); } sum += ch[i]; }
        if (sum != E) { fprintf(stderr, "bad witness sum\n"); exit(4); }
        pp++;
    }
    else { nowit++; printf("NOWITNESS"); for (int i = 0; i < 6; i++) printf(" %d^%d", P[i], Ex[i]); printf("\n"); }
}

/* exact: is prefix5 * q^e non-deficient?  S*sig(q,e) >= 2*N*q^e */
static int nondef(u128 N, u128 S, u64 q, int e) { return S * sig(q, e) >= 2 * N * ipow(q, e); }
/* primitive conditions that depend on q (Python's prim(q)): lowering q's exponent, or any prefix exponent, gives deficient */
static int prim(u128 N, u128 S, u64 q, int e) {
    if (S * sig(q, e - 1) >= 2 * N * ipow(q, e - 1)) return 0;
    for (int i = 0; i < 5; i++) {
        u128 m = 1, t = 1;
        for (int k = 0; k < 5; k++) { int f = Ex[k] - (k == i); m *= ipow(P[k], f); t *= sig(P[k], f); }
        if (t * sig(q, e) >= 2 * m * ipow(q, e)) return 0;
    }
    return 1;
}

static unsigned char *seg; static int *bp; static int nbp;
static void last(u128 N, u128 S, u64 p0) {
    for (int e = 1; e <= 2; e++) {
        if (!nondef(N, S, p0, e)) continue;
        u64 lo = p0, hi = p0;
        while (nondef(N, S, hi, e)) hi *= 2;
        while (hi - lo > 1) { u64 mid = (lo + hi) / 2; if (nondef(N, S, mid, e)) lo = mid; else hi = mid; }
        u64 qmax = lo;
        if (!prim(N, S, qmax, e)) continue;
        u64 l = p0 - 1, h = qmax;
        while (h - l > 1) { u64 mid = (l + h) / 2; if (mid >= p0 && prim(N, S, mid, e)) h = mid; else l = mid; }
        u64 qlo = h;
        Ex[5] = e;
        /* segmented sieve over [qlo, qmax] */
        const u64 W = 1 << 22;
        for (u64 a = qlo; a <= qmax; a += W) {
            u64 b = a + W - 1; if (b > qmax) b = qmax;
            memset(seg, 1, b - a + 1);
            for (int j = 0; j < nbp; j++) {
                u64 p = bp[j]; if (p * p > b) break;
                u64 st = (a + p - 1) / p * p; if (st < p * p) st = p * p;
                for (u64 x = st; x <= b; x += p) seg[x - a] = 0;
            }
            for (u64 x = a; x <= b; x++) if (seg[x - a] && x > 1 && (x & 1)) {
                if ((u64)bp[nbp - 1] * bp[nbp - 1] < x) { fprintf(stderr, "base primes too small\n"); exit(3); }
                P[5] = (int)x; leaf();
            }
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: emax2_tail p^e p^e p^e p^e\n"); return 2; }
    for (int i = 0; i < 4; i++) if (sscanf(argv[i + 1], "%d^%d", &P[i], &Ex[i]) != 2) return 2;
    int LIM = 2000000; nbp = 0; bp = malloc(sizeof(int) * 200000);
    { unsigned char *c = calloc(LIM + 1, 1); for (int i = 2; i <= LIM; i++) if (!c[i]) { bp[nbp++] = i; for (long j = (long)i * i; j <= LIM; j += i) c[j] = 1; } free(c); }
    seg = malloc(1 << 22);
    u128 N4 = 1, S4 = 1;
    for (int i = 0; i < 4; i++) { N4 *= ipow(P[i], Ex[i]); S4 *= sig(P[i], Ex[i]); }
    if (S4 >= 2 * N4) { printf("prefix non-deficient\n"); return 0; }
    for (u64 q = P[3] + 2;; q += 2) {
        /* stop when A4*(q/(q-1))^2 <= 2 */
        if (S4 * q * q <= 2 * N4 * (q - 1) * (q - 1)) break;
        if (!isprime_small(q)) continue;
        for (int e = 1; e <= 2; e++) {
            u128 N5 = N4 * ipow(q, e), S5 = S4 * sig(q, e);
            if (S5 >= 2 * N5) break;
            P[4] = (int)q; Ex[4] = e;
            last(N5, S5, q + 2);
            fprintf(stderr, "progress p5=%llu^%d done found=%llu pp=%llu nowitness=%llu perfect=%llu\n", q, e, found, pp, nowit, perfect);
        }
    }
    printf("prefix %s %s %s %s found=%llu perfect=%llu pp=%llu nowitness=%llu maxq=%llu\n", argv[1], argv[2], argv[3], argv[4],
           found, perfect, pp, nowit, maxq);
    return nowit ? 1 : 0;
}
