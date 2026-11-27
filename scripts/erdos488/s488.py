import numpy as np, random, sys
def ratio(A,X):
    mx=max(A); b=np.zeros(X+1,bool)
    for a in A: b[a::a]=True
    c=np.cumsum(b); d=c[1:]/np.arange(1,X+1)  # d[i]=delta(i+1)
    d=d[mx-1:]  # n>=mx
    suf=np.maximum.accumulate(d[::-1])[::-1]  # max over m>=n
    r=suf[1:]/d[:-1]
    i=int(np.argmax(r)); return r[i], mx+i
random.seed(int(sys.argv[1])); L=int(sys.argv[2])
best=(0,None)
for it in range(int(sys.argv[3])):
    k=random.randint(1,12); A=sorted(random.sample(range(2,L),k))
    cur,_=ratio(A,40*max(A))
    for step in range(300):
        B=set(A)
        x=random.randrange(2,L)
        if x in B and len(B)>1: B.remove(x)
        else: B.add(x)
        B=sorted(B); r,_=ratio(B,40*max(B))
        if r>=cur: A,cur=B,r
    if cur>best[0]: best=(cur,A); print(round(cur,5),A,ratio(A,40*max(A))[1],flush=True)
