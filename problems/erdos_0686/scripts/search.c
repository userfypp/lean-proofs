// search prod_{i=1..k}(m+i) = N * prod_{i=1..k}(n+i), m>=n+k, via long double logs (two pointers)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int exact(long N,int k,long n,long m){u64 ps[3]={2305843009213693951ULL,4611686018427387847ULL,1000000000000000003ULL};for(int t=0;t<3;t++){u64 p=ps[t];u128 a=1,b=N%p;for(int i=1;i<=k;i++){a=a*(u64)((m+i)%p)%p;b=b*(u64)((n+i)%p)%p;}if(a!=b)return 0;}return 1;}
int main(int argc,char**argv){
  long N=atol(argv[1]); int K1=atoi(argv[2]), K2=atoi(argv[3]); long NMAX=atol(argv[4]);
  long double lN=logl((long double)N);
  for(int k=K1;k<=K2;k++){
    long double L=0; for(int i=1;i<=k;i++) L+=logl((long double)i); // n=0
    long m=0; long double Lm=L;
    for(long n=0;n<=NMAX;n++){
      if(n>0) L+=logl((long double)(n+k))-logl((long double)n);
      long double T=L+lN;
      while(Lm<T-1e-12L){ m++; Lm+=logl((long double)(m+k))-logl((long double)m); }
      if(fabsl(Lm-T)<1e-12L*(1+T) && m>=n+k){ for(long mm=m-2;mm<=m+2;mm++) if(mm>=n+k && exact(N,k,n,mm)) printf("%ld %d %ld %ld\n",N,k,n,mm);}
    }
  }
  return 0;
}
