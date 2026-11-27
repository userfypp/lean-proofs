// collisions lcm(n+1..n+k) == lcm(m+1..m+k), m>=n+k, via 64-bit hash of prime-power signature
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint32_t *spf; static uint64_t H(uint64_t p,int e){uint64_t x=p*0x9E3779B97F4A7C15ULL^((uint64_t)e<<56)^0x1234567;x^=x>>31;x*=0xBF58476D1CE4E5B9ULL;x^=x>>29;return x;}
typedef struct{uint64_t h;uint32_t n;}E; int cmp(const void*a,const void*b){const E*x=a,*y=b;return x->h<y->h?-1:x->h>y->h?1:(x->n<y->n?-1:x->n>y->n);}
int main(int argc,char**argv){int N=atoi(argv[1]),K=atoi(argv[2]); spf=calloc(N+K+2,4);
 for(uint32_t i=2;i<=N+K;i++) if(!spf[i]) for(uint32_t j=i;j<=N+K;j+=i) if(!spf[j]) spf[j]=i;
 E*a=malloc(sizeof(E)*N); uint32_t P[4096];int ex[4096];
 for(int k=2;k<=K;k++){ for(int n=0;n<N;n++){ int np=0;
   for(int i=1;i<=k;i++){ uint32_t x=n+i; while(x>1){uint32_t p=spf[x];int e=0;while(x%p==0){x/=p;e++;} int f=-1; for(int t=0;t<np;t++) if(P[t]==p){f=t;break;} if(f<0){P[np]=p;ex[np]=e;np++;} else if(e>ex[f]) ex[f]=e; } }
   uint64_t h=0; for(int t=0;t<np;t++) h+=H(P[t],ex[t]); a[n].h=h; a[n].n=n; }
  qsort(a,N,sizeof(E),cmp); int c=0;
  for(int i=0;i+1<N;i++) for(int j=i+1;j<N&&a[j].h==a[i].h;j++){ int d=abs((int)a[j].n-(int)a[i].n); if(d>=k){ if(c<5) printf("k=%d: n=%u m=%u\n",k,a[i].n,a[j].n); c++; } }
  printf("k=%d collisions(disjoint)=%d\n",k,c); fflush(stdout); }
}
