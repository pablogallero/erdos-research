/* Random 2C2-saturated families that contain the chain [i] (notes/poset-span.md, session 267). Tests, family by family:
     loops   number of members with l = r (without 0 and [n]) is 2n - 1 - #{t : A_t != A_{t+1}}            (proved by hand)
     K       chain sets C_k are initial for r and final for l                                              (proved by hand)
     star    the lemma on the sets C_{k-1} + x_{e+1} and its dual                                          (proved by hand)
     H1      the positions 1..n-1 can be matched to members outside the chain that are incomparable to C_i (conjecture; gives 2n)
     width   #{l < t} >= 2|A_t| + [A_t in D_t] + width of the traces of the members that cross t - 1       (conjecture; gives 2n)
     H3      as H1 but each member may only use its two end positions, canonical chain                     (FALSE, about 1 in 10^6 for n = 7)
   gcc -O2 -o two_chains two_chains.c && ./two_chains N CPU_SECONDS SEED      (N <= 8). A line with "BAD" is a counterexample. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned u;
#define pc __builtin_popcount
#define cmp(a,b) (((a)&(b))==(a)||((a)&(b))==(b))
#define sub(a,b) (((a)&(b))==(a))
static int n, m, M; static u full, F[600]; static int l[600], r[600], As[601], Bs[601], h[601];
static unsigned long long s = 88172645463325252ULL;
static u rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (u)(s >> 16); }
static int blocked(u X) { /* does F + X contain an induced 2C2? */
  for (int i = 0; i < m; i++) if (cmp(F[i], X)) { static u R[600]; int k = 0;
    for (int j = 0; j < m; j++) if (!cmp(F[j], X) && !cmp(F[j], F[i])) R[k++] = F[j];
    for (int a = 0; a < k; a++) for (int b = 0; b < a; b++) if (cmp(R[a], R[b])) return 1; }
  return 0; }
typedef struct { double k; u S; } W; static int cw(const void *a, const void *b) { double x = ((W *)a)->k, y = ((W *)b)->k; return x < y ? -1 : x > y; }
static void family(void) { static W w[4096]; m = 0; for (int i = 0; i <= n; i++) F[m++] = (1u << i) - 1;
  int mode = rnd() % 6, N = 0; double sc = (rnd() % 40) / 10.0, wt[12]; for (int i = 0; i < n; i++) wt[i] = (rnd() % 1000) / 500.0 - 1;
  for (u S = 1; S < full; S++) if (S & (S + 1)) { double q = (rnd() % 10007) / 10007.0, t = 0; for (int i = 0; i < n; i++) if (S >> i & 1) t += wt[i];
    int d = abs(2 * pc(S) - n); w[N].S = S; w[N++].k = mode == 0 ? q : mode == 1 ? pc(S) + sc * q : mode == 2 ? -pc(S) + sc * q : mode == 3 ? d + sc * q : mode == 4 ? -d + sc * q : t + sc * q; }
  qsort(w, N, sizeof(W), cw); for (int q = 0; q < N; q++) if (!blocked(w[q].S)) F[m++] = w[q].S; }
static void levels(void) { /* the sets D(S) form a chain D_0 < ... < D_M; l(S) = index of D(S), r(S) = last t with S not in D_t */
  static int ds[600], seen[601], lev[601], rep[601]; memset(seen, 0, sizeof seen); M = -1;
  for (int a = 0; a < m; a++) { ds[a] = 0; for (int b = 0; b < m; b++) ds[a] += b != a && sub(F[b], F[a]); seen[ds[a]] = 1; }
  for (int z = 0; z <= m; z++) if (seen[z]) lev[z] = ++M;
  for (int a = 0; a < m; a++) { l[a] = lev[ds[a]]; rep[l[a]] = a; }
  for (int a = 0; a < m; a++) for (int t = M; t >= 0; t--) if (rep[t] == a || !sub(F[a], F[rep[t]])) { r[a] = t; break; }
  for (int t = 1; t <= M; t++) { u A = 0, B = full; for (int a = 0; a < m; a++) { if (r[a] < t) A |= F[a]; if (l[a] >= t) B &= F[a]; }
    As[t] = A; Bs[t] = B; h[t] = 0; for (int a = 0; a < m; a++) if (r[a] < t && F[a] == A) h[t] = 1; } }
static int lo[600], hi[600], K, mt[64], vis[64], ends;
static int aug(int g) { for (int i = lo[g]; i <= hi[g]; i++) { if ((ends && i != lo[g] && i != hi[g]) || vis[i]) continue; vis[i] = 1; if (mt[i] < 0 || aug(mt[i])) { mt[i] = g; return 1; } } return 0; }
static int matching(void) { memset(mt, -1, sizeof mt); int q = 0; for (int g = 0; g < K; g++) { memset(vis, 0, sizeof vis); q += aug(g); } return q; }
static void intervals(u *C) { K = 0; for (int x = 0; x < m; x++) { int p = 0, q = n; while (p < n && sub(C[p + 1], F[x])) p++; while (q > 0 && sub(F[x], C[q - 1])) q--; if (p < q) { lo[K] = p + 1; hi[K++] = q - 1; } } }
static int m2[600]; static char v2[600];
static int au2(u *T, int k, int x) { for (int y = 0; y < k; y++) if (y != x && !v2[y] && sub(T[x], T[y])) { v2[y] = 1; if (m2[y] < 0 || au2(T, k, m2[y])) { m2[y] = x; return 1; } } return 0; }
static int width(u *T, int k) { int q = 0; for (int x = 0; x < k; x++) m2[x] = -1; for (int x = 0; x < k; x++) { memset(v2, 0, sizeof v2); q += au2(T, k, x); } return k - q; }
static int star(u *C) { /* for each e: a member >= C_{e-1}+x, x = x_{e+1}, missing x_e; or C_{a-1}+x in F, a < e; or S1, S2 as in the notes */
  for (int e = 1; e < n; e++) { u x = C[e + 1] & ~C[e]; int al = 0; for (int j = 0; j < m; j++) if ((F[j] & x) && !sub(C[e], F[j])) { int p = 0; while (sub(C[p + 1], F[j])) p++; if (p + 1 > al) al = p + 1; }
    if (al == 0) return 0;
    if (al == e) continue;
    int ok = 0; for (int j = 0; j < m; j++) if ((F[j] & x) && sub(F[j], C[al] | x) && F[j] != (C[al] | x)) ok = 1;
    if (!ok) return 0; }
  return 1; }
static void show(const char *what) { printf("BAD %s |F|=%d:", what, m); for (int a = 0; a < m; a++) { putchar(' '); if (!F[a]) putchar('0'); for (int i = 0; i < n; i++) if (F[a] >> i & 1) putchar('1' + i); printf("[%d,%d]", l[a], r[a]); } puts(""); }
int main(int c, char **v) { if (c < 4) return 2; n = atoi(v[1]); double T0 = atof(v[2]); s ^= (unsigned long long)atoi(v[3]) * 0x9E3779B97F4A7C15ULL; full = (1u << n) - 1;
  for (int i = 0; i < 30; i++) rnd();
  clock_t t0 = clock(); long fam = 0, tight = 0, bad[6] = {0}; int mn = 999;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < T0) { family(); levels(); fam++; if (m < mn) mn = m; tight += m == 2 * n;
    int loops = 0, prog = 0; for (int a = 0; a < m; a++) loops += l[a] == r[a] && l[a] > 0 && l[a] < M; for (int t = 1; t < M; t++) prog += As[t] != As[t + 1];
    if (loops != 2 * n - 1 - prog) { bad[0]++; show("loops"); }
    /* canonical chain: through all A_t and B_t */
    u C[16]; int k = 0; C[0] = 0; for (int t = 1; t <= M; t++) for (int z = 0; z < 2; z++) { u X = z ? Bs[t] : As[t]; if (!sub(C[k], X) && !sub(X, C[k])) { bad[1]++; show("chain"); } while (C[k] != X && sub(C[k], X)) { u d = X & ~C[k]; C[k + 1] = C[k] | (d & -d); k++; } }
    if (k != n) { bad[1]++; show("chain length"); continue; }
    int okK = 1; for (int q = 0; q <= n; q++) for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) { if (sub(F[a], C[q]) && !sub(F[b], C[q]) && r[a] > r[b]) okK = 0; if (sub(C[q], F[a]) && !sub(C[q], F[b]) && l[a] < l[b]) okK = 0; }
    if (!okK) { bad[1]++; show("K"); }
    int st = star(C); { u G[600], E[16]; for (int a = 0; a < m; a++) { G[a] = F[a]; F[a] = full & ~F[a]; } for (int q = 0; q <= n; q++) E[q] = full & ~C[n - q]; st &= star(E); memcpy(F, G, sizeof(u) * m); }
    if (!st) { bad[2]++; show("star"); }
    u Z[16]; for (int q = 0; q <= n; q++) Z[q] = (1u << q) - 1; ends = 0; intervals(Z); if (matching() < n - 1) { bad[3]++; show("H1"); } intervals(C); if (matching() < n - 1) { bad[3]++; show("H1 canonical"); }
    ends = 1; if (matching() < n - 1) bad[5]++;
    for (int t = 2; t < M; t++) { u T[600]; int q = 0, N = 0; for (int x = 0; x < m; x++) { N += l[x] < t; if (l[x] < t && r[x] >= t) { u z = F[x] & ~As[t]; int d = 0; for (int y = 0; y < q; y++) d |= T[y] == z; if (!d) T[q++] = z; } } if (N < 2 * pc(As[t]) + h[t] + width(T, q) - 1) { bad[4]++; show("width"); break; } } }
  printf("n=%d families %ld (size 2n: %ld) min %d | failures: loops %ld, chain/K %ld, star %ld, H1 %ld, width %ld | H3 (known false) %ld\n", n, fam, tight, mn, bad[0], bad[1], bad[2], bad[3], bad[4], bad[5]); return 0; }
