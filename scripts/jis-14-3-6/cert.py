import math, itertools
def Gseq(a,b,N):
    g=[0,a,b]
    while len(g)<=N: g.append(g[-1]+g[-2])
    return g
def inst(a,b,l,m,n,g):
    k=l-1
    A=math.gcd(math.gcd(g[m+k]*g[n-2*k],g[m]*g[n]),g[m+2*k]*g[n-k])
    B=math.gcd(math.gcd(g[m]*g[n-k],g[m+2*k]*g[n-2*k]),g[m+k]*g[n])
    D=[math.gcd(g[m+i],g[n-i]) for i in range(2*k+1)]
    return A,B,D
for l in range(4,10):
    found=None
    for (a,b) in [(1,1),(2,1),(1,2),(3,1),(1,3),(3,2),(2,3)]:
        g=Gseq(a,b,400)
        diffs=[];eqs=[]
        for m in range(1,90):
            for n in range(2*(l-1)+1,140):
                A,B,D=inst(a,b,l,m,n,g)
                (diffs if A!=B else eqs).append((m,n,D))
        if not diffs: continue
        # need one diff instance whose every D_i divides some D' of a single equal instance set (few instances)
        best=None
        for (m,n,D) in sorted(diffs,key=lambda t:max(t[2])):
            need=set(D); cover=[]
            for v in sorted(need):
                e=next(((m2,n2,j) for (m2,n2,D2) in eqs for j,x in enumerate(D2) if x%v==0 and x>0),None)
                if e is None: cover=None;break
                cover.append((v,e))
            if cover is not None: best=((m,n,D),cover);break
        if best: found=((a,b),best);break
    print(l,found)

