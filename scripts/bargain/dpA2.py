# factorization of 0120120 in affine A2 into reflections u i u^-1 with total depth 6
import itertools
A=[[2,-1,-1],[-1,2,-1],[-1,-1,2]]
def act(w,x):
    x=list(x)
    for s in reversed(w): x[s]-=sum(A[s][r]*x[r] for r in range(3))
    return tuple(x)
E=[(1,0,0),(0,1,0),(0,0,1)]
def m(w): return tuple(act(w,e) for e in E)
R=[(len(u)+1,u,i,u+(i,)+u[::-1]) for k in range(3) for u in itertools.product(range(3),repeat=k) for i in range(3)]
t=m((0,1,2,0,1,2,0))
n=0
for a,b,c in itertools.product(R,repeat=3):
    if a[0]+b[0]+c[0]<=6 and m(a[3]+b[3]+c[3])==t: print(a[:3],b[:3],c[:3]); n+=1
print(n)
for w in [(0,1,2,0,1,2,0)[:k] for k in range(1,8)]: print(w[-1],[act(w,e) for e in E])
