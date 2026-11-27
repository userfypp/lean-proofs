#include <stdio.h>
#include <stdlib.h>
// returns of canonical orbit from center at u: z_{u+1}=-u, z_{k+1}=2z-k*sgn(z), stop at z==0
int main(int argc,char**argv){ long U=atol(argv[1]), N=atol(argv[2]);
 for(long u=1;u<=U;u++){ long z=-u,k=u+1; int cnt=0; printf("%ld:",u);
  while(k<N && cnt<6){ if(z==0){printf(" %ld",k); cnt++; z=-k; k++; continue;} long s=z>0?1:-1; z=2*z-k*s; k++; }
  printf("\n"); }
}
