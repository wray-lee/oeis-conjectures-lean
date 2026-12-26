"""Independent check: coef/heights from simple roots (BFS on roots) vs the crossing formula of RhMain.coef."""
import sys
from fractions import Fraction as Q
def run(n,a,b,depth):
    N=2*n+2
    # simple roots as vectors in Z^n + delta (last coordinate), perms as pairs
    def vec(d,de=0):
        v=[0]*(n+1)
        for i,c in d.items(): v[i-1]=c
        v[n]=de; return tuple(v)
    S=[];lab=[]
    e0={'s':(vec({1:1}),(-1,1)),'l':(vec({1:2}),(-1,1)),'e':(vec({1:1,2:1}),(-1,2))}[a]
    eM={'s':(vec({n:-1},1),(n,n+2)),'l':(vec({n:-2},2),(n,n+2)),'e':(vec({n:-1,n-1:-1},1),(n-1,n+2))}[b]
    S.append(e0)
    for j in range(1,n): S.append((vec({j+1:1,j:-1}),(j,j+1)))
    S.append(eM)
    def perm(x,y):
        def f(i):
            if (i-x)%N==0: return i+y-x
            if (i-y)%N==0: return i+x-y
            if (i+x)%N==0: return i+x-y
            if (i+y)%N==0: return i+y-x
            return i
        return tuple(f(i) for i in range(1,n+1))
    def app(p,i):
        q,r=divmod(i,N)
        if r in(0,n+1): return i
        return q*N+(p[r-1] if r<=n else N-p[N-r-1])
    def comp(p,q): return tuple(app(p,q[i]) for i in range(n))
    ip=lambda u,v:sum(u[i]*v[i] for i in range(n))
    sp=[perm(*s[1]) for s in S]
    m=n+1
    seen={}
    fr=[(tuple(int(i==j) for i in range(m)),S[j][0],sp[j]) for j in range(m)]
    for r in fr: seen[r[0]]=r
    for _ in range(depth):
        nx=[]
        for c,v,p in fr:
            for i in range(m):
                k=Q(2*ip(v,S[i][0]),ip(S[i][0],S[i][0])); assert k.denominator==1; k=int(k)
                c2=list(c);c2[i]-=k;c2=tuple(c2)
                if min(c2)<0 or c2 in seen: continue
                v2=tuple(v[t]-k*S[i][0][t] for t in range(n+1))
                r=(c2,v2,comp(sp[i],comp(p,sp[i])))
                seen[c2]=r; nx.append(r)
        fr=nx
    def cr(j,x,y):
        lo,hi=min(x,y),max(x,y)
        return sum(1 for c in range(lo+1,hi+1) if (c-j-1)%N==0 or (c+j)%N==0)
    bad=0
    for c,v,p in seen.values():
        crs=[sum(cr(j,i,p[i-1]) for i in range(1,n+1)) for j in range(n+1)]
        L=False
        for i in range(1,n+1):
            if p[i-1]!=i and (i+p[i-1])%N==0:
                L=((a if (i+p[i-1])//N%2==0 else b)!='s')
        co=[x if L else x//2 for x in crs]
        w=[1]*(n+1); w[0]={'s':1,'l':Q(1,2),'e':0}[a]; w[n]={'s':1,'l':Q(1,2),'e':0}[b]
        ok=sum(x*y for x,y in zip(w,co))==sum(c)
        # single coefficients
        if a!='e': ok&= w[0]*co[0]==c[0]
        else: ok&= co[0]==2*c[0] and (co[1]==c[0]+c[1] if n>=3 else True)
        if b!='e': ok&= w[n]*co[n]==c[n]
        else: ok&= co[n]==2*c[n] and co[n-1]==c[n]+c[n-1]
        for j in range(2 if a=='e' else 1, n-1 if b=='e' else n): ok&= co[j]==c[j]
        if not ok:
            bad+=1
            if bad<4: print(a,b,c,v,p,crs,co)
    print(n,a,b,'roots',len(seen),'bad',bad)
for n in (3,4,5):
    for a in 'sle':
        for b in 'sle':
            if n==3 and a==b=='e': continue
            run(n,a,b,14)
