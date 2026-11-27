# z-dynamics with integer z (dyadic y). z_{k+1}=2z-k*s, |z|<=k+1, forced s=sign z if |z|>1
import sys
def run(k0,z0,N):
    st={z0:1}; events=[]
    for k in range(k0,N):
        st={z:c for z,c in st.items() if abs(z)!=k+1}   # drop trivial
        if not st: events.append((k,'DEAD')); break
        br=[z for z in st if abs(z)<=1]
        if br: events.append((k,len(st),sorted(br),sum(st.values())))
        ns={}
        for z,c in st.items():
            for s in ((1,-1) if abs(z)<=1 else ((1,) if z>0 else (-1,))):
                z2=2*z-k*s
                ns[z2]=ns.get(z2,0)+c
        st=ns
    return events,len(st)
ev,n=run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
for e in ev: print(e)
print("final live",n)
