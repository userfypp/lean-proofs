# Exact rational check of every intermediate claim of the proof, up to degree DEG.
from fractions import Fraction as Fr
from math import factorial
import itertools, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check import T
DEG=48
def vp(x,p):
    if x==0: return 10**9
    x=Fr(x); n,d=x.numerator,x.denominator; v=0
    while n%p==0: n//=p; v+=1
    while d%p==0: d//=p; v-=1
    return v
def mul(a,b): 
    c=[Fr(0)]*(DEG+1)
    for i,x in enumerate(a):
        if x:
            for j in range(DEG+1-i): c[i+j]+=x*b[j]
    return c
def exp_series(s):  # s[0]==0 ; exp via recurrence n e_n = sum k s_k e_{n-k}
    e=[Fr(0)]*(DEG+1); e[0]=Fr(1)
    for n in range(1,DEG+1): e[n]=sum(k*s[k]*e[n-k] for k in range(1,n+1))/n
    return e
def inv(a):
    b=[Fr(0)]*(DEG+1); b[0]=1/a[0]
    for n in range(1,DEG+1): b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))/a[0]
    return b
bad=[]; nchk=0; cnt={'mono':0,'pure':0,'pairs':0}
for k in (2,4,6,8,10,12,18,20,24,30,36,42,60,72,90,210):
  for p in (2,3,5,7):
    a=vp(k,p); kp=k//p**a; q=p**(a+1); cnt['pairs']+=1
    divs=[l for l in range(1,DEG+1) if k%l==0]
    Linf=[d*p**i for d in range(1,kp+1) if kp%d==0 for i in range(0,8) if d*p**i<=DEG]
    # (1) EGF equals sum T_k(c) x^c/c!
    F=exp_series([Fr(0)]+[Fr((-1)**(l-1),l) if (k%l==0) else Fr(0) for l in range(1,DEG+1)])
    t=T(k,DEG)
    if any(F[c]!=Fr(t[c],factorial(c)) for c in range(DEG+1)): bad.append(('EGF',k,p))
    # (2) E(y) p-integral, coefficient of y is 1
    E=exp_series([Fr(0)]+[Fr(1,l) if l in Linf else Fr(0) for l in range(1,DEG+1)])
    if any(vp(x,p)<0 for x in E) or E[1]!=1: bad.append(('E',k,p))
    # (3) V=E(-x)^{-1} p-integral, V0=V1=1
    Em=[E[i]*(-1)**i for i in range(DEG+1)]; V=inv(Em)
    if any(vp(x,p)<0 for x in V) or V[0]!=1 or V[1]!=1: bad.append(('V',k,p))
    # (4) R and factorization F = V exp R
    R=[Fr(0)]*(DEG+1)
    for l in Linf:
        if k%l: R[l]+=Fr((-1)**l,l)
    if any(R[n]!=0 and n%q for n in range(DEG+1)): bad.append(('Rdeg',k,p))
    eR=exp_series(R)
    if mul(V,eR)!=F: bad.append(('factor',k,p))
    # (5) e_n=0 unless q|n ; v(e_qN) = -g(N)
    for n in range(1,DEG+1):
        nchk+=1
        if n%q and eR[n]!=0: bad.append(('e0',k,p,n))
        if n%q==0:
            N=n//q; g=N*(a+1)+vp(factorial(N),p)
            if vp(eR[n],p)!=-g: bad.append(('eval',k,p,n))
    # (6) dominance: enumerate monomials of exp R at degree qN (N<=3) and check strict inequality for non-pure ones
    ts=[l for l in range(1,DEG+1) if R[l]!=0]
    for N in range(1,4):
        n=q*N
        if n>DEG: break
        g=N*(a+1)+vp(factorial(N),p)
        def rec(i,rem,mono):
            if rem==0:
                val=sum(m*vp(R[tt],p) for tt,m in mono)-sum(vp(factorial(m),p) for tt,m in mono)
                pure=(len(mono)==1 and mono[0][0]==q); cnt['mono']+=1; cnt['pure']+=pure
                if pure and val!=-g: bad.append(('pure',k,p,N))
                if not pure and val<=-g: bad.append(('dom',k,p,N,mono))
                return
            if i==len(ts): return
            tt=ts[i]
            for m in range(0,rem//tt+1): rec(i+1,rem-m*tt,mono+([(tt,m)] if m else []))
        rec(0,n,[])
print(cnt); print('checked k,p pairs; series coefficient checks',nchk,'; problems found:',bad[:10],len(bad))
