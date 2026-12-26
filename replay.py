"""Replay trees.txt independently, with rational arithmetic. Python 3.9+."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from itertools import permutations, combinations
from functools import lru_cache

k = F(5,8)

def require(test):
    if not test:
        raise ValueError("certificate rejected")

@lru_cache(None)
def root(a):
    # Rational bounds for sqrt(max(0,1-a^2)), checked by squaring.
    require(a >= 0)
    rad = max(0, 1-a*a)
    D = 10**16
    n = isqrt((rad * D**2).__floor__())
    l,h = F(n,D), F(n+1,D)
    require(0 <= l and l*l <= rad <= h*h)
    return l, min(h,1)

def upper(a):
    return root(a)[1]

def lower(a):
    return root(a)[0]

def abcd(L,R):
    s,b,x,r = L
    t,B,X,P = R
    if b>t or x*r>1:
        return None
    c = upper(s)*upper(x*r)-s*x*r
    if c<0:
        return None
    Z = max(0,s*lower(B)-upper(s)*B)
    H = max(s,lower(t),b+Z,Z+lower(B)*lower(X*P)-B*X*P-X)
    gain = Z/X
    if B<1 and lower(B)>0 and 2*lower(B)>X:
        gain = max(gain,(1-X/(2*lower(B)))/(1+t))
    return H + b*(1-upper(s))*gain - (k*upper(r)+P*t*c)

def acdb(L,R):
    s,u = L
    t,U = R
    c = upper(s)*upper(u)-s*u
    if c<0:
        return None
    # m^2-s^2 = max(0,1-2s^2)
    D = max(0,1-2*t*t)/U + 2*(max(s,lower(t))-t*c)
    h = 1-2*s*s
    trig = 2*t*upper(s)*upper(u)+max(h*U,h*u)
    require(trig>=0)
    return k*k*D - U*min(1,trig)**2

def replay(encoded,extent,check):
    tokens = iter(encoded)
    margins = []
    def visit(lo,hi):
        mark = next(tokens)
        if mark == '.':
            m = check(lo,hi)
            if m is not None:
                require(m>0)
            margins.append(m)
            return
        require(mark in '0123')
        j = int(mark)
        require(j<len(lo))
        middle = (lo[j]+hi[j])/2
        require(lo[j] < middle < hi[j])
        def cut(end):
            return end[:j] + [middle] + end[j+1:]
        visit(lo,cut(hi))
        visit(cut(lo),hi)
    visit([F(0)]*len(extent),list(map(F,extent)))
    require(next(tokens,None) is None)
    tested = [m for m in margins if m is not None]
    print(check.__name__, 'leaves',len(margins),'excluded',margins.count(None),
          'smallest positive test margin >=', (10**9*min(tested)).__floor__(), '/ 10^9')

def combinatorics():
    def canon(p):
        return min(p,p[::-1])
    orders = {canon(p) for p in permutations('ABCD')}
    require(len(orders)==12)
    def edges(p):
        return {frozenset(p[i:i+2]) for i in range(3)}
    def ends(p):
        return frozenset((p[0],p[-1]))
    dist = {frozenset((p,q)) for p,q in combinations(orders,2)
            if ends(p) in edges(q) and ends(q) in edges(p)}
    forbidden = {frozenset((canon((a,b,c,d)),canon((a,c,d,b))))
                 for a,b,c,d in permutations('ABCD')}
    remaining = {frozenset(pair) for pair in combinations(orders,2)} - dist - forbidden
    adjacent = set()
    for p in orders:
        for j in range(3):
            q = p[:j]+(p[j+1],p[j])+p[j+2:]
            adjacent.add(frozenset((p,canon(q))))
    require(remaining==adjacent)
    for triple in combinations(orders,3):
        require(any(frozenset(pair) not in remaining for pair in combinations(triple,2)))
    print('unordered pairs: distance',len(dist),'ABCD/ACDB',len(forbidden),
          'adjacent',len(remaining),'remaining triangles 0')

if __name__=='__main__':
    small,large = Path(__file__).with_name('trees.txt').read_text(encoding='ascii').splitlines()
    replay(small,[1,1],acdb)
    replay(large,[1,1,2,1],abcd)
    combinatorics()
