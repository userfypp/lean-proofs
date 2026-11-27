import sys
def apfree(xs):
    # order a list of integers (an AP-structured set) avoiding monotone 3-APs: split by parity recursively
    if len(xs)<=2: return xs
    base=min(xs)
    ev=[x for x in xs if (x-base)%2==0]; od=[x for x in xs if (x-base)%2==1]
    # recursion on halves
    return [base+2*y for y in apfree([(x-base)//2 for x in ev])]+[base+1+2*y for y in apfree([(x-base-1)//2 for x in od])]
def cand(name,K):
    seq=[0]
    for k in range(K):
        P=list(range(2**k,2**(k+1))); N=[-x for x in P]
        if name=='NP': seq+=apfree(N)+apfree(P)
        if name=='PN': seq+=apfree(P)+apfree(N)
        if name=='full': seq+=apfree(sorted(N+P))
        if name=='alt':
            a=apfree(P); b=apfree(N); 
            for x,y in zip(a,b): seq+=[x,y]
    return seq
name=sys.argv[1]; K=int(sys.argv[2]); s=cand(name,K)
print(len(s)); print(*s)
