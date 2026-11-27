#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){ long N=atol(argv[1]); long z=0,k=1;
 while(k<N){ if(z==0){printf("%ld\n",k); fflush(stdout); z=-k; k++; continue;} if(z>0) z=2*z-k; else z=2*z+k; k++; }
 return 0;}
