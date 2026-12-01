# Independent check: T_k(c) by enumerating S_c for c <= 9, k <= 60, compared with check.T.
# Independent check 1: T_k(c) by brute-force enumeration of S_c (no recurrence, no EGF).
import itertools, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check import T
def sign(perm):
    n=len(perm); seen=[False]*n; s=1
    for i in range(n):
        if not seen[i]:
            j=i; L=0
            while not seen[j]: seen[j]=True; j=perm[j]; L+=1
            if L%2==0: s=-s
    return s
def power_is_id(perm,k):
    n=len(perm); seen=[False]*n
    for i in range(n):
        if not seen[i]:
            j=i; L=0
            while not seen[j]: seen[j]=True; j=perm[j]; L+=1
            if k%L: return False
    return True
mism=0; tot=0
for c in range(0,10):
    perms=list(itertools.permutations(range(c)))
    for k in range(1,61):
        bf=sum(sign(p) for p in perms if power_is_id(p,k))
        tot+=1
        if bf!=T(k,c)[c]: mism+=1; print('MISMATCH',k,c,bf,T(k,c)[c])
print('brute force vs recurrence:',tot,'cases, mismatches',mism)
