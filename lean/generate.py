from pathlib import Path
from math import isqrt
from itertools import count
D=2**32
def lo(x):return isqrt(max(0,D*D-x*x))
def hi(x):return min(D,lo(x)+1)
def up(x,y=D):return -(-x//y)
def terms(b,first):
 s,t,v,V,x,X,r,R=b
 q,Q=lo(t),hi(s)
 if not first:
  A=hi(v)
  C=max(0,up(Q*A-s*v))
  M=max(q,s)
  B=max(0,(q*q-t*t)//V)
  J=max(0,min(D,up(2*t*Q*A+max((D*D-2*s*s)*i for i in (v,V)),D*D)))
  assert Q*A<s*v or 64*V*J*J+50*t*C*D<25*B*D*D+50*M*D*D
  return q,Q,A,C,M,B,J
 p=lo(V)
 a=lo(up(X*R))
 A=hi(x*r//D)
 Y=hi(r)
 C=max(0,up(Q*A*D-s*x*r,D*D))
 Z=max(0,(s*p-Q*V)//D)
 H=max(s,q,v+Z,Z+(a*p*D-V*X*R)//(D*D)-X)
 W=Z*D//X
 if p>0:W=max(W,(2*p-X)*D*D//(2*p*(D+t)))
 G=D-Q
 assert t<v or D*D<x*r or Q*A*D<s*x*r or 5*Y*D*D+8*R*t*C<8*H*D*D+8*v*G*W,b
 return q,Q,p,a,A,Y,C,Z,H,W,G
def tup(x):return '⟨'+','.join(map(str,x))+'⟩'
def visit(b):
 c=next(it)
 if c=='.':return (b,'.leaf '+tup(terms(b,first)),1,None)
 j=int(c)
 m=(b[2*j]+b[2*j+1])//2
 a=list(b);a[2*j+1]=m
 d=list(b);d[2*j]=m
 l=visit(a);r=visit(d)
 return b,f'.fork {j} {m} ({l[1]}) ({r[1]})',l[2]+r[2],(j,m,l,r)
def emit(node):
 b,s,n,k=node
 if n<=90:
  name='part'+str(next(serial))
  out.write(f'def {name} : Tree {kind} := {s}\ntheorem {name}_ok : test check{kind} {tup(b)} {name} = true := by decide +kernel\n')
  return name,name+'_ok'
 j,m,l,r=k
 L,P=emit(l);R,T=emit(r)
 return f'(.fork {j} {m} {L} {R})',f'(Bool.and_eq_true_iff.mpr ⟨{P},{T}⟩)'
for first,line in enumerate(Path('../trees.txt').read_text().splitlines()):
 it=iter(line)
 kind='I' if first else 'II'
 serial=count()
 b=[0,D,0,D,0,2*D,0,D]
 node=visit(b)
 assert next(it,None)==None
 with open('Tree'+kind+'.lean','w',encoding='utf8') as out:
  out.write('import Check\nnamespace FourBalls.Cert.T'+kind+'\nset_option maxHeartbeats 4000000\n')
  tree,proof=emit(node)
  out.write(f'def tree : Tree {kind} := {tree}\ntheorem accepted : test check{kind} {tup(b)} tree = true := {proof}\n')
  out.write(f'#print axioms accepted\nend FourBalls.Cert.T{kind}\n')
 print(kind,node[2],next(serial))
