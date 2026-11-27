// Exhaustive search for Steiner system S(t,t+1,v) via dancing links (exact cover).
// usage: steiner v t  [prefix of forced blocks via symmetry breaking built in]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int V,T,K;
static int nitems; static int *itemid; // map bitmask->item index via hash
#define MAXN 200000
static int L[MAXN],R[MAXN],U[MAXN],Dn[MAXN],C[MAXN],S[MAXN],RowOf[MAXN];
static int nodes;
static uint32_t *rows; static int nrows;
static long long cnt_nodes=0, sols=0;
static int idx_of(uint32_t m){ // rank t-subset bitmask
  // combinatorial number system
  int r=0,i=0; for(int b=0;b<V;b++) if(m>>b&1){ i++; // C(b,i)
     long long c=1; for(int j=0;j<i;j++){ c=c*(b-j)/(j+1);} r+=c; }
  return r; }
static void cover(int c){ L[R[c]]=L[c]; R[L[c]]=R[c]; for(int i=Dn[c];i!=c;i=Dn[i]) for(int j=R[i];j!=i;j=R[j]){ U[Dn[j]]=U[j]; Dn[U[j]]=Dn[j]; S[C[j]]--; } }
static void uncover(int c){ for(int i=U[c];i!=c;i=U[i]) for(int j=L[i];j!=i;j=L[j]){ S[C[j]]++; U[Dn[j]]=j; Dn[U[j]]=j; } L[R[c]]=c; R[L[c]]=c; }
static int sol[4096]; static int depth_max=0;
static int SPLIT=-1,NP=1,ID=0; static long long splitcnt=0;
static void search(int k){ if(k==SPLIT){ long long me=splitcnt++; if(me%NP!=ID) return; } cnt_nodes++; if((cnt_nodes&((1<<24)-1))==0){fprintf(stderr,"nodes %lld depth %d maxdepth %d\n",cnt_nodes,k,depth_max);}
  if(k>depth_max) depth_max=k;
  if(R[0]==0){ sols++; printf("SOLUTION found\n"); for(int i=0;i<k;i++){uint32_t m=rows[sol[i]]; for(int b=0;b<V;b++) if(m>>b&1) printf("%d ",b); printf("| ");} printf("\n"); fflush(stdout); exit(0);} 
  int c=R[0], best=S[c]; for(int j=R[c];j!=0;j=R[j]) if(S[j]<best){best=S[j];c=j;}
  if(best==0) return;
  cover(c); for(int r=Dn[c];r!=c;r=Dn[r]){ sol[k]=RowOf[r]; for(int j=R[r];j!=r;j=R[j]) cover(C[j]); search(k+1); for(int j=L[r];j!=r;j=L[j]) uncover(C[j]); } uncover(c); }
static long long binom(int n,int k){ if(k<0||k>n) return 0; long long c=1; for(int j=0;j<k;j++) c=c*(n-j)/(j+1); return c; }
int main(int argc,char**argv){ V=atoi(argv[1]); T=atoi(argv[2]); K=T+1;
  nitems=binom(V,T);
  // forced blocks (symmetry breaking) given as bitmasks in argv[3..]
  int nf=argc-3; uint32_t forced[64]; for(int i=0;i<nf;i++){ forced[i]=0; char*s=argv[3+i]; char*tok=strtok(s,","); while(tok){forced[i]|=1u<<atoi(tok); tok=strtok(0,",");} }
  // covered items by forced blocks
  char *cov=calloc(nitems,1);
  for(int f=0;f<nf;f++){ uint32_t m=forced[f]; for(int b=0;b<V;b++) if(m>>b&1){ uint32_t t=m&~(1u<<b); if(K==T+1){ int id=idx_of(t); if(cov[id]){fprintf(stderr,"forced overlap\n");return 1;} cov[id]=1; } } }
  // header
  nodes=nitems+1; for(int i=0;i<=nitems;i++){ L[i]=i-1; R[i]=i+1; U[i]=Dn[i]=i; S[i]=0; C[i]=i; }
  L[0]=nitems; R[nitems]=0;
  // remove covered items from header list
  for(int i=0;i<nitems;i++) if(cov[i]){ int c=i+1; L[R[c]]=L[c]; R[L[c]]=R[c]; }
  rows=malloc(sizeof(uint32_t)*binom(V,K)); nrows=0;
  for(uint32_t m=0;m<(1u<<V);m++) if(__builtin_popcount(m)==K){
    int ok=1; for(int b=0;b<V&&ok;b++) if(m>>b&1){ if(cov[idx_of(m&~(1u<<b))]) ok=0; }
    if(!ok) continue; int r=nrows++; rows[r]=m; int first=-1,prev=-1;
    for(int b=0;b<V;b++) if(m>>b&1){ int c=idx_of(m&~(1u<<b))+1; int x=nodes++; C[x]=c; RowOf[x]=r; U[x]=U[c]; Dn[x]=c; Dn[U[c]]=x; U[c]=x; S[c]++;
      if(first<0){first=x;L[x]=R[x]=x;} else { L[x]=prev; R[x]=first; R[prev]=x; L[first]=x; } prev=x; } }
  fprintf(stderr,"items %d (uncovered %d), rows %d, nodes %d\n",nitems,nitems-(int)0,nrows,nodes);
  if(getenv("NP")){NP=atoi(getenv("NP"));ID=atoi(getenv("ID"));SPLIT=atoi(getenv("SPLIT"));}
  search(0);
  fprintf(stderr,"split subtrees seen %lld\n",splitcnt); fprintf(stderr,"done: nodes %lld solutions %lld\n",cnt_nodes,sols); printf("NO SOLUTION (nodes %lld)\n",cnt_nodes); }
