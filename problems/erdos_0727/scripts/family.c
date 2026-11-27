// Share of t in [T1,T2) for which n=6t^2+11t+3 is good: (n+1)^2(n+2)^2 | C(2n,n).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int vchoose(uint64_t n, uint64_t p){int c=0;u128 q=p;while(q<=(u128)2*n){if((u128)2*(n%(uint64_t)q)>=q)c++;q*=p;}return c;}
int main(int argc,char**argv){
  uint64_t T1=strtoull(argv[1],0,10),T2=strtoull(argv[2],0,10),M=6*T2+6;
  uint32_t*spf=calloc(M+1,4);
  for(uint64_t i=2;i<=M;i++)if(!spf[i])for(uint64_t j=i;j<=M;j+=i)if(!spf[j])spf[j]=i;
  uint64_t good=0,tot=0;
  for(uint64_t t=T1;t<T2;t++){
    uint64_t n=6*t*t+11*t+3, f[4]={2*t+1,3*t+4,t+1,6*t+5};
    uint64_t ps[64];int es[64],k=0;
    for(int r=0;r<4;r++){uint64_t m=f[r];while(m>1){uint64_t p=spf[m];int e=0;while(m%p==0){m/=p;e++;}
      int i;for(i=0;i<k;i++)if(ps[i]==p){es[i]+=e;break;} if(i==k){ps[k]=p;es[k]=e;k++;}}}
    int ok=1;for(int i=0;i<k&&ok;i++)if(vchoose(n,ps[i])<2*es[i])ok=0;
    good+=ok;tot++;
  }
  printf("t in [%llu,%llu): %llu/%llu = %.4f\n",(unsigned long long)T1,(unsigned long long)T2,(unsigned long long)good,(unsigned long long)tot,(double)good/tot);
}
