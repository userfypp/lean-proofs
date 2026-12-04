"""Run with Python 3. Exact finite checks supporting gram_acarreos.md."""
from fractions import Fraction
from itertools import product
from math import comb

def mass(n):
    return comb(n + 2, 3) if n > 0 else 0

def gram_checks():
    sign_cases = pairs = 0
    for n in range(2, 12):
        for k in range(2, min(n, 7) + 1):
            h = k - 1
            aps = [(a, d, a * (n + 1 - a - h*d))
                   for d in range(1, (n-1)//h + 1)
                   for a in range(1, n-h*d + 1)]
            total = sum(w for _, _, w in aps)
            assert total == sum(mass(n-h*d) for d in range(1, (n-1)//h + 1))
            assert h*(total + mass(n)) >= comb(n+3, 4)
            for i in range(k):
                for j in range(i+1, k):
                    r = j-i
                    # Rectangle lengths scaled by r, so all calculations are integers.
                    for x in range(1, n+1):
                        for y in range(x, n+1, r):
                            length1 = max(0, (i+r)*x - i*y)
                            b = k-1-j
                            length2 = max(0, (b+r)*(n+1-y) - b*(n+1-x))
                            d = (y-x)//r
                            a = x-i*d
                            w = a*(n+1-a-h*d) if 1 <= a and a+h*d <= n else 0
                            assert length1*length2 == r*r*w
                            pairs += 1
            for f in product((-1, 1), repeat=n):
                energy = sum(w*sum(f[a-1+j*d] for j in range(k))**2 for a,d,w in aps)
                assert energy >= k*total - comb(k, 2)*mass(n)
                sign_cases += 1
    return sign_cases, pairs

def carry_check(k, dim, q):
    # lambda is absorbed by choosing its residue times n directly.
    def encode(targets):
        digits = [int(q*(x % 1)) for x in targets]
        return sum(d*q**i for i,d in enumerate(digits))
    def center(x):
        return (x + Fraction(1, 2)) % 1 - Fraction(1, 2)
    times = [i*k//(dim+1) for i in range(1, dim+1)]
    u = encode([Fraction(1,2) - Fraction(2*t-1, 2*k) for t in times])
    v = encode([Fraction(1,k)]*dim)
    counts = {}
    for j in range(k):
        word = []
        for i,t in enumerate(times, start=1):
            x = center(Fraction(u,q**i)) + j*center(Fraction(v,q**i))
            carry = (x + Fraction(1,2)) // 1
            assert carry == int(j >= t)
            word.append(carry)
        key = tuple(word)
        counts[key] = counts.get(key, 0) + 1
    assert len(counts) == dim+1 and max(counts.values()) <= (k+dim)//(dim+1)
    return list(counts.values())

if __name__ == "__main__":
    print("sign vectors across (N,k), rectangle comparisons:", gram_checks())
    print("carry run lengths:", carry_check(97, 9, 65537))
