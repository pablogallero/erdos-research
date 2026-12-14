/* Option H calibration (session 199): brute force over odd n <= B, independent of enum_root.py and of owf.
   Prints every odd primitive non-deficient n <= B with omega(n) = K and v_3(n) = E (E = -1: any) as "n".
   sigma by a divisor-sum sieve over odd numbers (exact, unsigned __int128-free: sigma(n) < 2^64 for n <= 1e9);
   primitive = sigma(n) >= 2n and sigma(n/p)*p < 2n for every prime p | n (n/p deficient; checking n/p suffices).
   Usage: brute_pnd B K E   (memory ~ 8.5 bytes per odd n <= B) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: brute_pnd B K E\n"); return 2; }
    uint64_t B = strtoull(argv[1], 0, 10);
    int K = atoi(argv[2]), E = atoi(argv[3]);
    uint64_t M = B / 2 + 1;                       /* odd n = 2i+1, i < M */
    uint64_t *sig = calloc(M, sizeof *sig);
    unsigned char *om = calloc(M, 1);
    uint32_t *lp = calloc(M, sizeof *lp);         /* least prime factor */
    if (!sig || !om || !lp) { fprintf(stderr, "oom\n"); return 2; }
    for (uint64_t d = 1; d <= B; d += 2)           /* divisor sums: sum of odd d over odd multiples */
        for (uint64_t m = d; m <= B; m += 2 * d) sig[m / 2] += d;
    for (uint64_t p = 3; p <= B; p += 2)
        if (lp[p / 2] == 0) {
            for (uint64_t m = p; m <= B; m += 2 * p) { om[m / 2]++; if (!lp[m / 2]) lp[m / 2] = (uint32_t)p; }
        }
    uint64_t cnt = 0;
    for (uint64_t n = 3; n <= B; n += 2) {
        if (om[n / 2] != K) continue;
        if (sig[n / 2] < 2 * n) continue;
        if (E >= 0) { int v = 0; uint64_t t = n; while (t % 3 == 0) { t /= 3; v++; } if (v != E) continue; }
        int prim = 1; uint64_t t = n;
        while (t > 1) {
            uint64_t p = lp[t / 2];
            while (t % p == 0) t /= p;
            uint64_t q = n / p;
            if (sig[q / 2] >= 2 * q) { prim = 0; break; }
        }
        if (prim) { printf("%llu\n", (unsigned long long)n); cnt++; }
    }
    fprintf(stderr, "B=%llu K=%d E=%d count=%llu\n", (unsigned long long)B, K, E, (unsigned long long)cnt);
    return 0;
}
