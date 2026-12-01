// Simulated annealing search for the gadget used in problems/txgraffiti_0003.
// Usage: cc -O2 -o search_gadget search_gadget.c -lm && ./search_gadget 7 200000 1
// Arguments: number k of internal variables (4k+2 divisible by 3), iterations, seed.
// Prints FOUND ... when R0 (outer literal false) has excess >= 1 and Ra (clauses with the
// outer literal removed) has excess >= 0. Literal 1000 is the outer literal.
// Search for a gadget U(a): internal vars 1..k, each literal exactly twice, outer literal a (var 0, positive) exactly twice,
// clauses of size 3 on distinct vars. Want: R0 = U with a false: excess >= 1; Ra = U without a-clauses: excess >= 0.
// excess(R) = min over partial assignments of internal vars (valid: each unassigned var has both polarities in unsat clauses)
//             of (#unsat clauses - #unassigned vars).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int k,C; static int lit[64][3]; // literal: +v / -v, v in 0..k (0 = a)
static int val[32]; // 1 true, -1 false, 0 unassigned
static int active[64];
static int best;
static int nsat;
static int istrue(int l){ if(l==1000) return 0; int v=abs(l); return (l>0?val[v]==1:val[v]==-1); }
static void eval_leaf(){
  int uns=0, una=0; unsigned long long unsatmask=0;
  for(int c=0;c<C;c++){ if(!active[c]) continue; if(!(istrue(lit[c][0])||istrue(lit[c][1])||istrue(lit[c][2]))){uns++; unsatmask|=1ULL<<c;} }
  if(uns==0) nsat++;
  for(int v=1;v<=k;v++) if(val[v]==0){ una++; int pos=0,neg=0;
    for(int c=0;c<C;c++) if(unsatmask>>c&1) for(int j=0;j<3;j++){ if(lit[c][j]==v)pos=1; if(lit[c][j]==-v)neg=1; }
    if(!pos||!neg) return; }
  if(uns-una<best) best=uns-una;
}
static void rec(int v){ if(v>k){ eval_leaf(); return; } for(int s=-1;s<=1;s++){ val[v]=s; rec(v+1);} val[v]=0; }
// returns excess, sets nsat (number of full satisfying assignments counted among leaves -- counts partial too; use only zero test)
static int excess(int mode){ // mode 0: R0 (a false), mode 1: Ra (drop a-clauses)
  for(int c=0;c<C;c++){ active[c]=1; if(mode==1) for(int j=0;j<3;j++) if(lit[c][j]==0+0 && 0) ; }
  if(mode==1) for(int c=0;c<C;c++) for(int j=0;j<3;j++) if(abs(lit[c][j])==0 && lit[c][j]==0) active[c]=0;
  best=1000; nsat=0; rec(1); return best; }
// we encode a as literal value 100 to distinguish from var 0 issues
int main(int argc,char**argv){
  k=atoi(argv[1]); long iters=atol(argv[2]); unsigned seed=atoi(argv[3]); srand(seed);
  int S=4*k+2; if(S%3){fprintf(stderr,"bad k\n");return 1;} C=S/3;
  int slots[200]; int m=0; for(int v=1;v<=k;v++){slots[m++]=v;slots[m++]=v;slots[m++]=-v;slots[m++]=-v;} slots[m++]=1000; slots[m++]=1000;
  // random valid arrangement
  int ok;
  do{ for(int i=S-1;i>0;i--){int j=rand()%(i+1);int t=slots[i];slots[i]=slots[j];slots[j]=t;}
      ok=1; for(int c=0;c<C;c++){int a=abs(slots[3*c]),b=abs(slots[3*c+1]),d=abs(slots[3*c+2]); if(a==b||a==d||b==d)ok=0;} }while(!ok);
  // objective
  #define LOAD() for(int c=0;c<C;c++)for(int j=0;j<3;j++)lit[c][j]=slots[3*c+j];
  // evaluation: replace istrue to handle 1000 as false; mode1 drop clauses containing 1000
  double T=1.0; int cur=-1000, curb=0;
  for(long it=0; it<iters; it++){
    int i=rand()%S, j=rand()%S; if(i/3==j/3) continue; int t=slots[i];slots[i]=slots[j];slots[j]=t;
    int bad=0; for(int c0 = 0; c0<2; c0++){int c=(c0?j:i)/3; int a=abs(slots[3*c]),b=abs(slots[3*c+1]),d=abs(slots[3*c+2]); if(a==b||a==d||b==d)bad=1;}
    if(bad){t=slots[i];slots[i]=slots[j];slots[j]=t; continue;}
    LOAD();
    // R0
    for(int c=0;c<C;c++) active[c]=1;
    int ns=0; for(int A=0;A<(1<<k);A++){ int ok=1; for(int c=0;c<C&&ok;c++){ int sat=0; for(int jj=0;jj<3;jj++){int l=lit[c][jj]; if(l==1000)continue; int v=abs(l); int b=(A>>(v-1))&1; if((l>0&&b)||(l<0&&!b)){sat=1;break;}} if(!sat)ok=0;} ns+=ok; }
    int e0=-5; if(ns==0){ best=1000; nsat=0; rec(1); e0=best; }
    for(int c=0;c<C;c++){active[c]=1; for(int jj=0;jj<3;jj++) if(lit[c][jj]==1000) active[c]=0;}
    int ea=-5; if(e0>=1){ best=1000; nsat=0; rec(1); ea=best; }
    int score = (e0>=1?100:0) + 10*(e0<1?e0:1) - (ns>50?50:ns) + (ea>=0?0:-30*(1-ea));
    if(score>=cur || exp((score-cur)/T) > (double)rand()/RAND_MAX){ cur=score; }
    else { t=slots[i];slots[i]=slots[j];slots[j]=t; continue; }
    if(it%2000==0){ fprintf(stderr,"it=%ld score=%d e0=%d ea=%d nsat=%d\n",it,cur,e0,ea,ns); }
    if(e0>=1 && ea>=0){ printf("FOUND k=%d e0=%d ea=%d:",k,e0,ea); for(int c=0;c<C;c++){printf(" (");for(int jj=0;jj<3;jj++)printf("%d%s",lit[c][jj],jj<2?",":"");printf(")");} printf("\n"); fflush(stdout); return 0; }
    T*=0.9999; if(T<0.05)T=0.05;
  }
}
