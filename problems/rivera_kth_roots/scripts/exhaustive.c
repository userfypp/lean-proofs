// Exhaustive check for c <= 40 over every even D dividing lcm(1..40): T_k(c) depends on k only through
// gcd(k, lcm(1..c)). Checks Conjecture 1.4 and the valuation formula.  cc -O2 -o exhaustive exhaustive.c -lgmp
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>
#define CMAX 40
int primes[]={2,3,5,7,11,13,17,19,23,29,31,37}; int np=12;
int maxexp[12]; long zeros=0, viol=0, fchecks=0, fbad=0;
int vp_mpz(mpz_t x,int p){ if(mpz_sgn(x)==0) return 1000; mpz_t t; mpz_init_set(t,x); int v=0; while(mpz_divisible_ui_p(t,p)){mpz_divexact_ui(t,t,p);v++;} mpz_clear(t); return v; }
int vpfact(int n,int p){int v=0; while(n){n/=p; v+=n;} return v;}
int main(){
  for(int i=0;i<np;i++){ int e=0; long pp=primes[i]; while(pp*primes[i]<=CMAX){pp*=primes[i];} long x=1; while(x*primes[i]<=CMAX){x*=primes[i];e++;} maxexp[i]=e; }
  int ex[12]; for(int i=0;i<np;i++) ex[i]=0; ex[0]=1; // D even
  mpz_t T[CMAX+1], s, f, tmp; for(int c=0;c<=CMAX;c++) mpz_init(T[c]); mpz_init(s); mpz_init(f); mpz_init(tmp);
  long nD=0;
  while(1){
    // D = prod p^ex ; divisibility test l | D for l<=CMAX
    nD++;
    int divides[CMAX+1];
    for(int l=1;l<=CMAX;l++){ int ok=1; int x=l; for(int i=0;i<np;i++){ int v=0; while(x%primes[i]==0){x/=primes[i];v++;} if(v>ex[i]) ok=0; } divides[l]=ok; }
    mpz_set_ui(T[0],1);
    for(int c=1;c<=CMAX;c++){ mpz_set_ui(s,0); mpz_set_ui(f,1);
      for(int l=1;l<=c;l++){ if(l>1) mpz_mul_ui(f,f,c-l+1);
        if(divides[l]){ mpz_mul(tmp,f,T[c-l]); if(l%2) mpz_add(s,s,tmp); else mpz_sub(s,s,tmp);} }
      mpz_set(T[c],s); }
    for(int c=2;c<=CMAX;c++) if(mpz_sgn(T[c])==0){ zeros++; // check c(c-1) | D
        long cc=(long)c*(c-1); int ok=1; long x=cc; for(int i=0;i<np;i++){int v=0; while(x%primes[i]==0){x/=primes[i];v++;} if(v>ex[i]) ok=0;} if(x!=1) ok=0; if(!ok){viol++; printf("VIOLATION c=%d\n",c);} }
    for(int i=0;i<np;i++){ int p=primes[i], a=ex[i]; long q=1; for(int j=0;j<=a;j++) q*=p;
      for(long N=1; q*N<=CMAX; N++) for(int e=0;e<2;e++){ long c=q*N+e; if(c>CMAX) continue; fchecks++;
        int pred=vpfact(c,p)-N*(a+1)-vpfact(N,p); if(vp_mpz(T[c],p)!=pred){fbad++;} } }
    // next exponent vector
    int i=0; while(i<np){ ex[i]++; if(ex[i]<=maxexp[i]) break; ex[i]=(i==0?1:0); i++; } if(i==np) break;
  }
  printf("D count %ld, zeros %ld, violations %ld, formula checks %ld, formula mismatches %ld\n",nD,zeros,viol,fchecks,fbad);
}
