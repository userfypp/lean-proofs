// read n then n ints (sequence prefix); report first monotone 4-AP (positions increasing) found, by max position
#include <stdio.h>
#include <stdlib.h>
int main(){ int n; scanf("%d",&n); int *a=malloc(n*sizeof(int)); int mn=1<<30,mx=-(1<<30);
 for(int i=0;i<n;i++){scanf("%d",&a[i]); if(a[i]<mn)mn=a[i]; if(a[i]>mx)mx=a[i];}
 int R=mx-mn+1; int *pos=malloc(R*sizeof(int)); for(int i=0;i<R;i++)pos[i]=-1; for(int i=0;i<n;i++)pos[a[i]-mn]=i;
 long cnt=0; int best=n;
 for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ long d=(long)a[j]-a[i]; long c=a[j]+d, e=c+d;
   if(c<mn||c>mx||e<mn||e>mx) continue; int pc=pos[c-mn], pe=pos[e-mn]; if(pc>j && pe>pc){ cnt++; if(pe<best){best=pe;} if(cnt<=3) printf("AP: %d %d %ld %ld (pos %d %d %d %d)\n",a[i],a[j],c,e,i,j,pc,pe);} }
 printf("total %ld, earliest completion pos %d of %d\n",cnt,best,n); }
