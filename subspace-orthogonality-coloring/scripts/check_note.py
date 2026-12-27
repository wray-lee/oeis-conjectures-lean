# exact checks (k <= 3) of the counting lemma and of the averaged color bound, and the table of bounds
import itertools,random,math
from fractions import Fraction as Q
def dot(a,b): return bin(a&b).count('1')&1
def lag(k):
    n=2*k+1; one=(1<<n)-1
    E=[v for v in range(1<<n) if bin(v).count('1')%2==0]
    # canonical BFS over isotropic subspaces to avoid repeats
    cur={frozenset([0])}
    for d in range(k):
        nx=set()
        for sp in cur:
            for v in E:
                if v not in sp and all(dot(v,u)==0 for u in sp): nx.add(sp|{u^v for u in sp})
        cur=nx
    return n,one,E,list(cur)
for k in (1,2,3):
    n,one,E,F=lag(k)
    T=len(F); a1={sum(p in M for M in F) for p in E if p}
    a2={sum(p in M and q in M for M in F) for p in E for q in E if p and q and p<q and dot(p,q)==0} if k>1 else {0}
    assert len(a1)==1 and len(a2)==1
    a1=a1.pop();a2=a2.pop()
    assert Q(a1,T)==Q(1,2**k+1); assert k==1 or Q(a2,T)==Q(1,(2**k+1)*(2**(k-1)+1))
    # orthogonality facts
    for M in F:
        for m in M:
            assert all(dot(one^m,u)==0 for u in M)
    for m in E:
        for x in E:
            if m!=x: assert (dot(one^m,one^x)==0)==(dot(m,x)==1)
    lb=Q((4**k-2**k)*(2**(k-1)+1),(2**k+1)*(3*2**(k-1)-1))
    # random partitions of E into isotropic classes: average number of colours on M
    worst=None
    for t in range(200 if k<3 else 60):
        random.seed(t); vs=E[:]; random.shuffle(vs)
        if t%2: # greedy by whole Lagrangians
            Fs=F[:]; random.shuffle(Fs); col={}
            for i,M in enumerate(Fs):
                for v in M: col.setdefault(v,i)
        else:
            cls=[];col={}
            for v in vs:
                for i,c in enumerate(cls):
                    if all(dot(v,u)==0 for u in c): c.append(v);col[v]=i;break
                else: cls.append([v]);col[v]=len(cls)-1
        av=Q(sum(len({col[v] for v in M}) for M in F),T); mx=max(len({col[v] for v in M}) for M in F)
        assert av>=1+lb
        worst=min(worst,(av,mx)) if worst else (av,mx)
    print('k',k,'n',n,'#M',T,'a1',a1,'a2',a2,'s >=',lb,'=',float(lb),'ceil',math.ceil(lb),'min avg seen',float(worst[0]),worst[1])
def N(r):
    # number of nonzero subspaces of F_2^r via Galois numbers
    g=[1,2]
    for i in range(2,r+1): g.append(2*g[-1]+(2**(i-1)-1)*g[-2])
    return g[r]-1
for k in range(1,9):
    lb=Q((4**k-2**k)*(2**(k-1)+1),(2**k+1)*(3*2**(k-1)-1))
    print('n',2*k+1,'omega',max(2*k+1,N(k)+1),'chi >=',N(k)+1+math.ceil(lb))
