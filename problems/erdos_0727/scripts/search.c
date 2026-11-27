// Finds n <= N with (n+1)^2 (n+2)^2 | C(2n,n), using Kummer: v_p(C(2n,n)) = #{i>=1 : 2*(n mod p^i) >= p^i}.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int vchoose(uint64_t n, uint64_t p){ int c=0; uint64_t q=p; while(q<=2*n){ if(2*(n%q)>=q) c++; if(q>(UINT64_MAX/p)) break; q*=p;} return c;}
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10); uint32_t *spf=calloc(N+3,4);
  for(uint64_t i=2;i<=N+2;i++) if(!spf[i]) for(uint64_t j=i;j<=N+2;j+=i) if(!spf[j]) spf[j]=i;
  uint64_t cnt=0, next=10;
  for(uint64_t n=1;n<=N;n++){
    int ok=1;
    for(int t=1;t<=2&&ok;t++){ uint64_t m=n+t; while(m>1){ uint64_t p=spf[m]; int a=0; while(m%p==0){m/=p;a++;} if(vchoose(n,p)<2*a){ok=0;break;} } }
    if(ok){cnt++; if(argc>2) printf("%llu\n",(unsigned long long)n);}
    if(n==next){fprintf(stderr,"%llu %llu\n",(unsigned long long)n,(unsigned long long)cnt); next*=10;}
  }
  fprintf(stderr,"%llu %llu\n",(unsigned long long)N,(unsigned long long)cnt);
}
