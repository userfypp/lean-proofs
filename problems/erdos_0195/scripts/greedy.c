// greedy permutation of Z avoiding monotone 4-APs, with safety rule:
// x may be appended only if for every placed b with a=2b-x placed before b, the value x+(x-b) is already placed.
#include <stdio.h>
#include <stdlib.h>
#define OFF 4000000
int pos[2*OFF+1]; int seq[400000];
int ok(int x,int n){ if(x<-OFF/4||x>OFF/4) return 0;
 for(int i=0;i<n;i++){ int b=seq[i]; long d=(long)x-b; long a=b-d; if(a<-OFF||a>OFF) continue; int pa=pos[a+OFF]; if(pa<0||pa>=i) continue;
   long e=x+d; if(e<-OFF||e>OFF) return 0; if(pos[e+OFF]<0) return 0; }
 return 1; }
int main(int argc,char**argv){ int N=atoi(argv[1]); for(int i=0;i<2*OFF+1;i++)pos[i]=-1;
 int n=0; int lowest=0; // smallest |x| unplaced
 for(int step=0;step<N;step++){
   int placed=0;
   for(int r=lowest;r<OFF/4 && !placed;r++){ int cs[2]={-r,r}; for(int t=0;t<(r?2:1)&&!placed;t++){int x=cs[t]; if(pos[x+OFF]>=0)continue; if(ok(x,n)){pos[x+OFF]=n;seq[n++]=x;placed=1;}}}
   while(pos[lowest+OFF]>=0 && pos[-lowest+OFF]>=0) lowest++;
   if((step&(step+1))==0 || step==N-1){ int mx=0; for(int i=0;i<n;i++){int v=abs(seq[i]); if(v>mx)mx=v;} printf("step %d: all |x|<%d placed, max |x| used %d, last=%d\n",step+1,lowest,mx,seq[n-1]); fflush(stdout);}
 }
 FILE*f=fopen("greedy_seq.txt","w"); fprintf(f,"%d\n",n); for(int i=0;i<n;i++)fprintf(f,"%d ",seq[i]); fclose(f);
}
