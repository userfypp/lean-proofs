// Builds the cubic graph G_1 of problems/txgraffiti_0003 (50 vertices) from the gadget and
// computes, by exact branch and bound, its minimum maximal matching (mu*), its independent
// domination number (i) and its domination number (gamma).
//   cc -O2 -o check check.c && ./check
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
// gadget: internal variables 1..7, 8 = outer literal; negative = negated
static const int gadget[10][3] = {
  {2,-1,8},{2,-6,-5},{-7,-4,5},{-1,7,-2},{-7,6,3},{7,3,1},{-2,8,-5},{4,5,-6},{-3,-4,1},{6,4,-3}};
static int n; static u64 adj[64], all;
static int litv(int var, int pos) { return 2 * var + (pos ? 0 : 1); } // var 0..14
static void edge(int a, int b) { adj[a] |= 1ULL << b; adj[b] |= 1ULL << a; }
static int best;
static void mm(u64 Mt, u64 U, int sz) {  // minimum maximal matching
  if (sz >= best) return;
  u64 und = all & ~Mt & ~U, must = 0;
  for (u64 q = U; q; q &= q - 1) must |= adj[__builtin_ctzll(q)];
  must &= und;
  if (sz + (__builtin_popcountll(must) + 1) / 2 >= best) return;
  if (!und) { best = sz; return; }
  int u = __builtin_ctzll(und);
  for (u64 q = adj[u] & und; q; q &= q - 1) { int w = __builtin_ctzll(q); mm(Mt | (1ULL << u) | (1ULL << w), U, sz + 1); }
  if (!(adj[u] & U)) mm(Mt, U | (1ULL << u), sz);
}
static void dom(u64 D, u64 avail, int sz, int indep) {  // (independent) domination
  if (sz >= best) return;
  u64 und = ~D & all;
  if (!und) { best = sz; return; }
  if (sz + (__builtin_popcountll(und) + 3) / 4 >= best) return;
  int bc = 99; u64 bm = 0;
  for (u64 q = und; q; q &= q - 1) { int v = __builtin_ctzll(q); u64 c = (adj[v] | (1ULL << v)) & avail; int k = __builtin_popcountll(c); if (k < bc) { bc = k; bm = c; } }
  for (u64 q = bm; q; q &= q - 1) { int w = __builtin_ctzll(q); u64 nb = adj[w] | (1ULL << w);
    dom(D | nb, indep ? (avail & ~nb) : avail, sz + 1, indep); }
}
int main(void) {
  n = 50; all = (1ULL << n) - 1;
  // variables: 0 = x, 1..7 = copy A, 8..14 = copy B; literal vertices 0..29, clause vertices 30..49
  for (int v = 0; v < 15; v++) edge(litv(v, 1), litv(v, 0));
  for (int copy = 0; copy < 2; copy++)
    for (int j = 0; j < 10; j++)
      for (int p = 0; p < 3; p++) {
        int l = gadget[j][p], var, pos;
        if (abs(l) == 8) { var = 0; pos = (copy == 0); }
        else { var = abs(l) + 7 * copy; pos = l > 0; }
        edge(30 + 10 * copy + j, litv(var, pos));
      }
  for (int v = 0; v < n; v++) if (__builtin_popcountll(adj[v]) != 3) { printf("not cubic\n"); return 1; }
  best = n; mm(0, 0, 0); printf("mu* = %d\n", best);
  best = n; dom(0, all, 0, 1); printf("i = %d\n", best);
  best = n; dom(0, all, 0, 0); printf("gamma = %d\n", best);
  return 0;
}
