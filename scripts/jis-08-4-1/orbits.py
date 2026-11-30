import math
from fractions import Fraction
def system(d):
    S=[(i,j) for i in range(d) for j in range(d) if math.gcd(math.gcd(i,j),d)==1]
    U=[c for c in range(1,d) if math.gcd(c,d)==1]
    orb={}
    for x in S:
        if x in orb: continue
        o=sorted({((c*x[0])%d,(c*x[1])%d) for c in U})
        for y in o: orb[y]=o[0]
    reps=sorted(set(orb.values())); idx={r:k for k,r in enumerate(reps)}
    n=len(reps)
    # lumped column operator: M[t][s] = #successors of rep s landing in orbit t (well-defined by equivariance)
    M=[[0]*n for _ in range(n)]
    for s,(i,j) in enumerate(reps):
        for y in (((i)%d,(i+j)%d),((i+j)%d,j%d)): M[idx[orb[y]]][s]+=1
    # check lumpability: every member of orbit gives same successor-orbit multiset
    for x in S:
        succ=sorted(idx[orb[y]] for y in ((x[0],(x[0]+x[1])%d),((x[0]+x[1])%d,x[1])))
        i,j=orb[x]; assert succ==sorted(idx[orb[y]] for y in ((i,(i+j)%d),((i+j)%d,j))),x
    u=[1 if r[0]==0 else 0 for r in reps]           # orbit of (0,c) only; u counts states, orbits of i=0 are whole
    e=idx[orb[(0,1)]]
    return reps,M,u,e
def seq(M,u,e,R):
    n=len(M); f=[0]*n; f[e]=1; out=[]
    for r in range(R):
        out.append(sum(u[k]*f[k] for k in range(n)))
        f=[sum(M[t][s]*f[s] for s in range(n)) for t in range(n)]
    return out
for d in (22,27):
    reps,M,u,e=system(d)
    print(d,len(reps),'orbits; zero-first orbits',sum(u),'seq',seq(M,u,e,16))

def matvec(M,f): return [sum(M[t][s]*f[s] for s in range(len(f))) for t in range(len(M))]
def krylov_relation(M,e0,maxk=200):
    # returns coefficients c (Fractions) with M^K e0 = sum c_j M^j e0, K minimal
    vecs=[e0]; basis=[]  # echelon rows: (pivot, vec, combo)
    def reduce(v,combo):
        v=[Fraction(x) for x in v]; combo=list(combo)
        for p,b,cb in basis:
            if v[p]!=0:
                f=v[p]/b[p]; v=[a-f*c for a,c in zip(v,b)]
                combo=[a-f*c for a,c in zip(combo+[0]*(len(cb)-len(combo)),cb+[0]*(len(combo)-len(cb)))]
        return v,combo
    k=0; cur=e0
    while True:
        combo=[Fraction(0)]*k+[Fraction(1)]
        v,combo=reduce(cur,combo)
        piv=next((i for i,x in enumerate(v) if x!=0),None)
        if piv is None:
            # 0 = sum combo_j M^j e0, combo_k=1 -> M^k e0 = -sum_{j<k} combo_j M^j e0
            return k,[-c for c in combo[:k]]
        basis.append((piv,v,combo)); k+=1; cur=matvec(M,cur)
d22=system(22); d27=system(27)
n1=len(d22[1]); n2=len(d27[1]); N=n1+n2
B=[[0]*N for _ in range(N)]
for t in range(n1):
    for s in range(n1): B[t][s]=d22[1][t][s]
for t in range(n2):
    for s in range(n2): B[n1+t][n1+s]=d27[1][t][s]
e=[0]*N; e[d22[3]]=1; e[n1+d27[3]]=1
u=d22[2]+[-x for x in d27[2]]
K,c=krylov_relation(B,e)
print('combined Krylov dim K =',K)
print('coeffs integral:',all(x.denominator==1 for x in c), [int(x) if x.denominator==1 else str(x) for x in c])
f=e; ok=True
for j in range(K):
    ok &= sum(a*b for a,b in zip(u,f))==0; f=matvec(B,f)
print('u . B^j e = 0 for j<K:',ok)
for name,(reps,M,uu,ee) in (('22',d22),('27',d27)):
    e0=[0]*len(M); e0[ee]=1; print(name,'single Krylov dim',krylov_relation(M,e0)[0])
