/* Diamond-saturated families of subsets of [n], by brute force (independent of the Lean proof).
 * Usage: brute N K : lists the number of diamond-saturated families with exactly K members, and classifies them:
 *   chain = a maximal chain; star = {} with all singletons; costar = [n] with all complements of singletons;
 *   other = anything else (printed; at most 20). "mid" counts those that contain neither {} nor [n].
 * Definitions as in ErdosResearch/DiamondSaturation.lean. Sets are bit masks; families are enumerated in increasing
 * order, pruned as soon as they contain a diamond.  Build: gcc -O2 -o /tmp/brute scripts/diamond/brute.c */
#include <stdio.h>
#include <stdlib.h>
static int n, K, N, f[64];
static unsigned long long total, chain, star, costar, other, mid;
static int sub(int a, int b) { return (a & ~b) == 0; }
static int ssub(int a, int b) { return a != b && sub(a, b); }
static int dia(int a, int b, int c, int d) { return ssub(a, b) && ssub(a, c) && ssub(b, d) && ssub(c, d) && !sub(b, c) && !sub(c, b); }
/* is there a diamond that uses s and three of the first m members? */
static int makes(int s, int m) {
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) {
        if (j == i) continue;
        for (int k = 0; k < m; k++) {
            if (k == i || k == j) continue;
            if (i < j && dia(s, f[i], f[j], f[k])) return 1;   /* s bottom */
            if (i < j && dia(f[k], f[i], f[j], s)) return 1;   /* s top */
            if (dia(f[i], s, f[j], f[k])) return 1;            /* s middle */
        }
    }
    return 0;
}
static void leaf(void) {
    int in = 0;
    for (int s = 0; s < N; s++) {
        while (in < K && f[in] < s) in++;
        if (in < K && f[in] == s) continue;
        if (!makes(s, K)) return;
    }
    total++;
    int hasE = f[0] == 0, hasU = f[K - 1] == N - 1, c = 1, st = hasE, co = hasU;
    for (int i = 0; i + 1 < K; i++) if (!sub(f[i], f[i + 1])) c = 0;
    for (int i = 0; i < K; i++) {
        int b = __builtin_popcount(f[i]);
        if (b > 1) st = 0;
        if (b < n - 1) co = 0;
    }
    if (!hasE && !hasU) mid++;
    if (c && K == n + 1) chain++;
    else if (st && K == n + 1) star++;
    else if (co && K == n + 1) costar++;
    else if (other++ < 20) { printf("other:"); for (int i = 0; i < K; i++) printf(" %x", f[i]); printf("\n"); }
}
static void rec(int m, int from) {
    if (m == K) { leaf(); return; }
    for (int s = from; s <= N - (K - m); s++) {
        if (makes(s, m)) continue;
        f[m] = s;
        rec(m + 1, s + 1);
    }
}
int main(int c, char **v) {
    if (c != 3) return 2;
    n = atoi(v[1]); K = atoi(v[2]); N = 1 << n;
    if (n < 0 || n > 6 || K < 0 || K > 64 || K > N) return 2;
    rec(0, 0);
    printf("n=%d size=%d saturated=%llu chain=%llu star=%llu costar=%llu other=%llu mid=%llu\n", n, K, total, chain, star, costar, other, mid);
    return 0;
}
