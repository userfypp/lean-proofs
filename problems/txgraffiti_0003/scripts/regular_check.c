// Reads graph6 lines on stdin (n <= 64) and computes exactly mu* (minimum maximal matching) and
// whether i (independent domination number) exceeds it. Prints graphs with i > mu*.
// Usage: nauty-geng -cq -d4 -D4 14 | ./regular_check
// For each graph6 on stdin (n<=64): compute ge = min maximal matching, i = min independent dominating set.
// Report max of i-ge, and print graphs with i>ge (or i>=ge if EQ env set).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static int n; static u64 adj[64];
static int best;
// ---- independent domination: I chosen, D dominated mask, F forbidden(in N[I])
static void idom(u64 D, int sz){
  if(sz>=best) return;
  u64 und = ~D & ((n==64)?~0ULL:((1ULL<<n)-1));
  if(!und){ best=sz; return; }
  // pick undominated vertex with fewest available candidates. candidates for dominating v: w in N[v], w not dominated (since dominated => in N[I] => can't add, actually dominated vertex w could still be addable if not adjacent to I and not in I... dominated means in N[I], so not addable)
  int bv=-1,bc=99; u64 bm=0;
  for(u64 t=und;t;t&=t-1){int v=__builtin_ctzll(t); u64 c=(adj[v]|(1ULL<<v))&und; int k=__builtin_popcountll(c); if(k<bc){bc=k;bv=v;bm=c; if(k<=1)break;}}
  if(bc==0) return;
  // lower bound: each added vertex dominates at most maxdeg+1 new
  for(u64 t=bm;t;t&=t-1){int w=__builtin_ctzll(t); idom(D|adj[w]|(1ULL<<w), sz+1); if(sz+1>=best) return;}
}
// ---- min maximal matching. state: matched mask Mt, unmatched-forever mask U.
static int bestm;
static void mm(u64 Mt, u64 U, int sz, int start){
  if(sz>=bestm) return;
  // find first undecided vertex
  u64 all=((n==64)?~0ULL:((1ULL<<n)-1));
  u64 und = all & ~Mt & ~U;
  // vertices in U require all neighbors matched: if a U vertex has neighbor in U -> invalid (checked when adding)
  // lower bound: undecided vertices adjacent to U must be matched: count them, need ceil(cnt/2) more edges
  u64 must=0; for(u64 t=U;t;t&=t-1) must|=adj[__builtin_ctzll(t)]; must&=und;
  int lb=(__builtin_popcountll(must)+1)/2; if(sz+lb>=bestm) return;
  if(!und){ bestm=sz; return; }
  int u=__builtin_ctzll(und);
  u64 av=adj[u]&und;
  for(u64 t=av;t;t&=t-1){int w=__builtin_ctzll(t); mm(Mt|(1ULL<<u)|(1ULL<<w),U,sz+1,0);}
  if(!(adj[u]&U)) mm(Mt,U|(1ULL<<u),sz,0);
}
int main(){ char s[512]; int maxd=-99; long cnt=0; int eq=getenv("EQ")!=NULL;
  while(fgets(s,sizeof s,stdin)){ int l=strlen(s); while(l&&(s[l-1]=='\n'||s[l-1]=='\r'))s[--l]=0;
    n=s[0]-63; memset(adj,0,sizeof adj); int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){int b=(s[1+k/6]-63)>>(5-k%6)&1;k++; if(b){adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;}}
    bestm=n; mm(0,0,0,0);
    best=bestm+1; idom(0,0); // finds i if i<=bestm
    int d = (best==bestm+1)?1:best-bestm; // d=1 means i>ge
    cnt++;
    if(d>maxd){maxd=d;}
    if(d>0 || (eq&&d==0)) {printf("%s ge=%d i%s%d\n",s,bestm,d>0?">":"=",d>0?bestm:best); fflush(stdout);}
  }
  fprintf(stderr,"graphs=%ld max(i-ge) capped=%d\n",cnt,maxd);
}
