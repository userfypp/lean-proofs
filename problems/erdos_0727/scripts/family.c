// Share of t in [t0, t0+W) for which n = F(t) satisfies ((n+1)...(n+k))^2 | C(2n, n).
// k = 2: F(t) = 6t^2 + 11t + 3.  k = 3: F(t) = 210t^2 + 391t + 179.
// The linear factors of n+1, ..., n+k are factored with a sieve over the window.
// usage: family <k> <t0> <W> [list]      (list: also print the good t)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef struct{u64 a,b;}Form;
static Form F3[6]={{6,5},{35,36},{1,1},{210,181},{14,13},{15,14}};
static Form F2[4]={{2,1},{3,4},{1,1},{6,5}};
static u64 N2,N1,N0; // n = N2 t^2 + N1 t + N0
static u128 nval(u64 t){return (u128)N2*t*t+(u128)N1*t+N0;}
static int carries(u128 n,u64 p,int need){
  int c=0,cr=0;
  while(n>0){u64 d=(u64)(n%p);n/=p;u64 s=2*d+cr;if(s>=p){cr=1;c++;if(c>=need)return c;}else cr=0;}
  return c;
}
static u64 inv(u64 a,u64 p){ // a^-1 mod p, gcd=1
  int64_t t0=0,t1=1;int64_t r0=p,r1=a%p;
  while(r1){int64_t q=r0/r1,x=r0-q*r1;r0=r1;r1=x;x=t0-q*t1;t0=t1;t1=x;}
  return t0<0?t0+p:t0;
}
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage: family <k> <t0> <W> [list]\n");return 1;}
  int k=atoi(argv[1]);u64 t0=strtoull(argv[2],0,10),W=strtoull(argv[3],0,10);int list=argc>4;
  Form*f;int nf;
  if(k==3){f=F3;nf=6;N2=210;N1=391;N0=179;}else if(k==2){f=F2;nf=4;N2=6;N1=11;N0=3;}else return 1;
  clock_t c0=clock();
  // sanity: pair products equal n+j
  for(u64 t=t0;t<t0+W;t++){
    u128 n=nval(t);
    for(int j=0;j<k;j++){
      u128 pr=(u128)(f[2*j].a*t+f[2*j].b)*(f[2*j+1].a*t+f[2*j+1].b);
      if(pr!=n+j+1){fprintf(stderr,"sanity fail t=%llu j=%d\n",(unsigned long long)t,j+1);return 2;}
    }
  }
  u64 maxv=0;for(int i=0;i<nf;i++){u64 v=f[i].a*(t0+W)+f[i].b;if(v>maxv)maxv=v;}
  u64 L=(u64)sqrtl((long double)maxv);while(L*L>maxv)L--;while((L+1)*(L+1)<=maxv)L++;
  // odd-only prime sieve up to L
  u64 half=L/2+1;unsigned char*comp=calloc(half+1,1);
  for(u64 i=1;(2*i+1)*(2*i+1)<=L;i++)if(!comp[i])for(u64 j=(2*i+1)*(2*i+1)/2;j<=half;j+=2*i+1)comp[j]=1;
  u64*cof=malloc(sizeof(u64)*nf*W);
  for(int i=0;i<nf;i++)for(u64 s=0;s<W;s++)cof[(u64)i*W+s]=f[i].a*(t0+s)+f[i].b;
  unsigned char*bad=calloc(W,1);
  unsigned short*ev=calloc(W,sizeof(unsigned short));
  u64*touch=malloc(sizeof(u64)*nf*(W>1024?W:1024)); // t touched by the current prime
  for(u64 p=2;p<=L;p=(p==2?3:p+2)){
    if(p>2&&comp[p/2])continue;
    u64 nt=0;
    for(int i=0;i<nf;i++){
      u64 a=f[i].a;if(a%p==0)continue;
      u64 r=(p-(f[i].b%p))%p*inv(a,p)%p; // t = -b/a mod p
      u64 s=(r+p-t0%p)%p;
      for(;s<W;s+=p){
        u64*c=&cof[(u64)i*W+s];int e=0;while(*c%p==0){*c/=p;e++;}
        if(!ev[s])touch[nt++]=s;
        ev[s]+=e;
      }
    }
    for(u64 q=0;q<nt;q++){u64 s=touch[q];
      if(!bad[s]&&carries(nval(t0+s),p,2*ev[s])<2*ev[s])bad[s]=1;
      ev[s]=0;}
  }
  // leftover primes (single exponent, prime > sqrt)
  for(int i=0;i<nf;i++)for(u64 s=0;s<W;s++){u64 c=cof[(u64)i*W+s];
    if(c>1&&!bad[s]&&carries(nval(t0+s),c,2)<2)bad[s]=1;}
  u64 good=0;
  for(u64 s=0;s<W;s++)if(!bad[s]){good++;if(list)printf("%llu\n",(unsigned long long)(t0+s));}
  double sec=(double)(clock()-c0)/CLOCKS_PER_SEC;
  printf("k=%d t0=%llu W=%llu good=%llu share=%.6f sec=%.1f\n",k,(unsigned long long)t0,(unsigned long long)W,(unsigned long long)good,(double)good/W,sec);
  return 0;
}
