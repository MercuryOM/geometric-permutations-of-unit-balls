"""Integer proof of two auxiliary inequalities. No libraries beyond Python 3."""
from math import isqrt
from pathlib import Path
from collections import Counter

Q = 1 << 32
K = 5 * Q // 8

def down(a,b):
    return (a*b)//Q

def up(a,b):
    return -((-a*b)//Q)

def coslo(a):
    return isqrt(max(0,Q*Q-a*a))

def coshi(a):
    return coslo(a)+1

def first(box):
    (s,S),(v,V),(x,X),(r,R) = box
    if v>S or r*x>Q*Q:
        return 'out'
    q=coslo(S)
    p=coslo(V)
    # v=sin B; s=sin(B+C); r=sin A/x
    Z=max(0,down(s,p)-up(coshi(s),V))
    H=max(q,s,v+Z,Z+down(coslo(up(R,X)),p)-up(up(R,X),V)-X)
    cost=up(coshi(s),coshi(down(r,x)))-down(s,down(r,x))
    if cost<0:
        return 'out'
    rhs=up(K,coshi(r))+up(up(R,S),cost)
    if H>rhs:
        return 'base'
    # z/x >= max(sin C / x, (1 - x/(2 cos B))/(1+s))
    w=max(Z*Q//X,0)
    if p:
        w=max(w,(2*p-X)*Q*Q//(2*p*(Q+S)))
    if H+down(down(v,max(0,Q-coshi(s))),w)>rhs:
        return 'gain'
    return ''

def second(box):
    (s,S),(u,U)=box
    q=coslo(S)
    cost=up(coshi(s),coshi(u))-down(s,u)
    if cost<0:
        return 'out'
    a=max(0,q*q-S*S)//U+2*(max(q,s)-up(S,cost))
    h=Q-2*down(s,s)
    L=up(2*up(S,coshi(s)),coshi(u))+up(h,U if h>=0 else u)
    L=min(Q,max(0,L))
    if K*K*a>U*L*L:
        return 'bound'
    return ''

def run(f,box,weights):
    todo=[(box,0)]
    tree=[]
    counts=Counter()
    deepest=0
    while todo:
        b,depth=todo.pop()
        status=f(b)
        if status:
            tree.append('.')
            counts[status]+=1
            deepest=max(depth,deepest)
            continue
        j=max(range(len(b)), key=lambda i: (b[i][1]-b[i][0])*weights[i])
        l,h=b[j]
        m=(l+h)//2
        if m<=l:
            raise ArithmeticError((f.__name__,b,[(l/Q,h/Q) for l,h in b]))
        tree.append(str(j))
        for t in [(m,h),(l,m)]:
            todo.append((b[:j]+[t]+b[j+1:],depth+1))
    print(f.__name__, counts, 'leaves',sum(counts.values()),'max depth',deepest,flush=True)

    return ''.join(tree)

if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and sys.argv[1:]!=['--emit']:
        raise SystemExit("usage: python verify.py [--emit]")
    tables=[]
    tables.append(run(second,[(0,Q)]*2,[4,1]))
    tables.append(run(first,[(0,Q),(0,Q),(0,2*Q),(0,Q)],[8,2,1,2]))
    if '--emit' in sys.argv:
        Path(__file__).with_name('trees.txt').write_bytes(('\n'.join(tables)+'\n').encode('ascii'))
