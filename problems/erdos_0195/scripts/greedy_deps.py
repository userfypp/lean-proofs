import sys
sys.setrecursionlimit(10000)
pos={}; seq=[]
def blockers(x):
    out=[]
    for i,b in enumerate(seq):
        d=x-b; a=b-d
        pa=pos.get(a)
        if pa is not None and pa<i:
            e=x+d
            if e not in pos: out.append(e)
    return out
def place(t,depth,trail):
    if t in pos: return True
    if depth>int(sys.argv[2]) or t in trail: return False
    for _ in range(50):
        bl=blockers(t)
        if not bl:
            pos[t]=len(seq); seq.append(t); return True
        bl.sort(key=abs)
        if not place(bl[0],depth+1,trail|{t}): return False
    return False
N=int(sys.argv[1])
for r in range(N+1):
    for t in ([0] if r==0 else [r,-r]):
        if not place(t,0,frozenset()):
            print('FAIL at',t,'len',len(seq),'maxabs',max(map(abs,seq))); print(blockers(t)[:10]); sys.exit()
print('covered [-%d,%d] with len %d, maxabs %d'%(N,N,len(seq),max(map(abs,seq))))
print(seq[:80])
