/* Trees of sets inside a simplicial complex: the least value of 2 #(leaves) + #(members with one next member above).

   gcc -O2 -o /tmp/tree_min tree_min.c && /tmp/tree_min 5        (G <= 5; 40 s and 10 MB for G = 5)
   /tmp/tree_min list 5                                          (seconds) prints the saturated families with {} and without
       [5], one per line: a number whose bit S is set if the set S is a member ({} is not written). For linear_tests.py trees

   D is a simplicial complex on at most G points, given by its smallest non-faces. A tree in D is a family F of faces with
   {} in F in which the members inside each member form a chain.
   F is saturated in D if every face S not in F contains two incomparable members, or lies in a member d that contains a
   member incomparable to S. If D is all sets but [m], these are the diamond-saturated families with {} and without [m].

   w(D)     least value of 2 #(leaves) + #(members with one next member above) over the saturated trees, by brute force.
   core(D)  number of points left after deleting dominated points one by one (v is dominated by u if every face S with v
            gives a face S + u).
   bound    p + max(2, core(D)), p = number of points of D (2 if p = 0).      CONJECTURE: w(D) >= bound.
   step     Let c_1, ..., c_r be the next members of {}. The part above c_i is a saturated tree in
            D_i = {S - c_i : c_i in S in D, no other c_j in S}, and (R) every face S that contains no c_j has some i with
            S not in c_i and S - c_i in D_i. So w(D) >= sum w(D_i), + 1 if r = 1. Counted: antichains with (R) where
            the bound fails this step, sum bound(D_i) (+ 1) < bound(D).
   R(D)     the largest function with R = 2 for no points that satisfies the step for all antichains with (R). R <= w. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SUB(a, b) (!((a) & ~(b)))
#define INC(a, b) (!SUB(a, b) && !SUB(b, a))
#define MAXC 7600
typedef unsigned Mask;                      /* a set of subsets of the G points, or one subset */
static int G, N;
static Mask up[32];                         /* up[S]: the sets that contain S */

/* all trees of non-empty sets, with the sets that saturation still needs */
static long ntrees, cap;
static Mask *members, *needs;
static char *value;
static int s[32], k;
static void save_tree(void) {
    int children[33] = {0}, v = 0;
    Mask fam = 0, need = 0;
    for (int i = 0; i < k; i++) {
        int parent = -1, size = -1;
        fam |= 1u << s[i];
        for (int j = 0; j < k; j++)
            if (j != i && SUB(s[j], s[i]) && __builtin_popcount(s[j]) > size) size = __builtin_popcount(s[j]), parent = j;
        children[parent + 1]++;
    }
    for (int i = 0; i <= k; i++) v += children[i] == 0 ? 2 : children[i] == 1;
    for (int S = 1; S < N; S++) {
        int ok = fam >> S & 1;
        for (int i = 0; i < k && !ok; i++)
            for (int j = 0; j < k && !ok; j++)
                ok = (INC(s[i], s[j]) && SUB(s[i] | s[j], S)) || (SUB(S, s[i]) && SUB(s[j], s[i]) && INC(s[j], S));
        if (!ok) need |= 1u << S;
    }
    if (ntrees == cap) {
        cap = cap ? 2 * cap : 1024;
        members = realloc(members, cap * sizeof *members), needs = realloc(needs, cap * sizeof *needs), value = realloc(value, cap);
        if (!members || !needs || !value) exit(3);
    }
    members[ntrees] = fam, needs[ntrees] = need, value[ntrees++] = v;
}
static void trees(int from) {
    save_tree();
    for (int S = from; S < N; S++) {
        int ok = 1;
        for (int i = 0; i < k && ok; i++)
            for (int j = 0; j < k && ok; j++)
                ok = !(INC(s[i], s[j]) && SUB(s[i] | s[j], S)) && !(INC(s[i], S) && SUB(s[i] | S, s[j]));
        if (ok) { s[k++] = S; trees(S + 1); k--; }
    }
}

/* all antichains of non-empty sets, and the complexes with these smallest non-faces */
static Mask anti[MAXC], faces[MAXC];
static int nc, u[32], nu, order[MAXC], w[MAXC], R[MAXC], bnd[MAXC];
static void antichains(int from) {
    Mask a = 0, above = 0;
    for (int i = 0; i < nu; i++) a |= 1u << u[i], above |= up[u[i]];
    if (nc == MAXC) exit(3);
    anti[nc] = a, faces[nc] = ~above & (N == 32 ? ~0u : (1u << N) - 1), order[nc] = nc, nc++;
    for (int S = from; S < N; S++) {
        int ok = 1;
        for (int i = 0; i < nu; i++) ok &= INC(u[i], S);
        if (ok) { u[nu++] = S; antichains(S + 1); nu--; }
    }
}
static int by_faces(const void *a, const void *b) {
    Mask x = faces[*(const int *)a], y = faces[*(const int *)b];
    return x < y ? -1 : x > y;
}
static int find(Mask D) {
    int lo = 0, hi = nc - 1;
    while (lo < hi) { int m = (lo + hi) / 2; if (faces[order[m]] < D) lo = m + 1; else hi = m; }
    if (faces[order[lo]] != D) exit(4);
    return order[lo];
}
static int points(Mask D) { int p = 0; for (int v = 0; v < G; v++) p += D >> (1 << v) & 1; return p; }
static int bound(Mask D) {
    int left = 0, core;
    for (int v = 0; v < G; v++) if (D >> (1 << v) & 1) left |= 1 << v;
    for (int again = 1; again;) {
        again = 0;
        for (int v = 0; v < G && !again; v++)
            for (int x = 0; x < G && !again; x++) {
                if (x == v || !(left >> v & 1) || !(left >> x & 1)) continue;
                int dominated = 1;
                for (int S = 1; S < N; S++)
                    if (SUB(S, left) && S >> v & 1 && D >> S & 1 && !(D >> (S | 1 << x) & 1)) dominated = 0;
                if (dominated) left &= ~(1 << v), again = 1;
            }
    }
    core = __builtin_popcount(left);
    return points(D) ? points(D) + (core < 2 ? 2 : core) : 2;
}
/* the parts D_i for the antichain c in D; 0 if c has a non-face or (R) fails, else the number of children */
static int parts(Mask D, Mask c, int *part) {
    int child[32], r = 0;
    Mask contain = 1, seen = 0;
    if (!c || c & ~D) return 0;
    for (int S = 1; S < N; S++) if (c >> S & 1) child[r++] = S, contain |= up[S];
    for (int i = 0; i < r; i++) {
        Mask Di = 0;
        for (int S = 0; S < N; S++) {
            int ok = !(S & child[i]) && D >> (S | child[i]) & 1;
            for (int j = 0; j < r && ok; j++) ok = j == i || !SUB(child[j], S | child[i]);
            if (ok) Di |= 1u << S;
        }
        for (int S = 1; S < N; S++) if (!SUB(S, child[i]) && Di >> (S & ~child[i]) & 1) seen |= 1u << S;
        part[i] = find(Di);
    }
    return D & ~contain & ~seen ? 0 : r;
}

int main(int argc, char **argv) {
    int list = argc > 2 && !strcmp(argv[1], "list");
    G = argc > 1 + list ? atoi(argv[1 + list]) : 0;
    if (G < 2 || G > 5) { fprintf(stderr, "usage: tree_min [list] G   (2 <= G <= 5)\n"); return 2; }
    N = 1 << G;
    for (int S = 1; S < N; S++) for (int T = 1; T < N; T++) if (SUB(S, T)) up[S] |= 1u << T;
    trees(1);
    if (list) {
        for (long t = 0; t < ntrees; t++)
            if (!(members[t] >> (N - 1)) && !(needs[t] & ~(1u << (N - 1)))) printf("%u\n", members[t]);
        return 0;
    }
    antichains(1);
    qsort(order, nc, sizeof *order, by_faces);
    long below = 0, sharp = 0, steps = 0, bad = 0, wbad = 0, rbelow = 0, rless = 0;
    for (int i = 0; i < nc; i++) {
        w[i] = 99, bnd[i] = bound(faces[i]);
        for (long t = 0; t < ntrees; t++)
            if (value[t] < w[i] && !(members[t] & ~faces[i]) && !(needs[t] & faces[i])) w[i] = value[t];
        below += w[i] < bnd[i], sharp += w[i] == bnd[i];
    }
    printf("G=%d: %ld trees, %d complexes; w < bound for %ld, w = bound for %ld\n", G, ntrees, nc, below, sharp);
    for (int p = 0; p <= G; p++)
        for (int i = 0; i < nc; i++) {
            if (points(faces[i]) != p) continue;
            R[i] = p ? 99 : 2;
            for (int c = 0; c < nc && p; c++) {
                int part[32], r = parts(faces[i], anti[c], part), sb = r == 1, sw = r == 1, sR = r == 1;
                if (!r) continue;
                for (int j = 0; j < r; j++) sb += bnd[part[j]], sw += w[part[j]], sR += R[part[j]];
                steps++, bad += sb < bnd[i], wbad += sw < w[i];
                if (sR < R[i]) R[i] = sR;
            }
            rbelow += R[i] < bnd[i], rless += R[i] < w[i];
            if (anti[i] == 1u << (N - 1)) printf("  all sets but [%d]: w = %d, R = %d, bound = %d\n", G, w[i], R[i], bnd[i]);
        }
    printf("  %ld steps; the bound fails %ld of them, w itself fails %ld\n", steps, bad, wbad);
    printf("  R < bound for %ld complexes, R < w for %ld\n", rbelow, rless);
    return below || rbelow;
}
