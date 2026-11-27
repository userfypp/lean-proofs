// n such that max_{m<n} (m + tau(m)) <= n + 2, segmented divisor-count sieve
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(int argc,char**argv){ uint64_t N=strtoull(argv[1],0,10); uint64_t B=1<<22;
 uint64_t sq=(uint64_t)sqrtl((long double)N)+2; char*isc=calloc(sq+1,1); uint32_t*pr=malloc(sizeof(uint32_t)*(sq/2+10)); int np=0;
 for(uint64_t i=2;i<=sq;i++) if(!isc[i]){pr[np++]=i; for(uint64_t j=i*i;j<=sq;j+=i)isc[j]=1;}
 uint64_t*rem=malloc(8*B); uint32_t*tau=malloc(4*B); uint64_t R=0; uint64_t best=0; uint64_t bestn=0;
 for(uint64_t L=1;L<N;L+=B){ uint64_t H=L+B; if(H>N)H=N; uint64_t len=H-L;
  for(uint64_t i=0;i<len;i++){rem[i]=L+i;tau[i]=1;}
  for(int k=0;k<np;k++){ uint64_t p=pr[k]; if(p*p>=H) break; uint64_t s=((L+p-1)/p)*p;
    for(uint64_t m=s;m<H;m+=p){ uint64_t i=m-L; int e=0; while(rem[i]%p==0){rem[i]/=p;e++;} tau[i]*=e+1; } }
  for(uint64_t i=0;i<len;i++){ if(rem[i]>1) tau[i]*=2; uint64_t n=L+i;
    if(n>1 && R<=n+6){ printf("n=%llu R=%llu\n",(unsigned long long)n,(unsigned long long)R); }
    if(n>1000 && R>n && R-n<5) {} 
    uint64_t v=n+tau[i]; if(v>R)R=v; }
 }
 fprintf(stderr,"done to %llu\n",(unsigned long long)N);
}
