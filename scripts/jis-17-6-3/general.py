from itertools import permutations
from math import gcd, factorial
from collections import Counter
def des(w,k): return sum(1 for i in range(len(w)-k) if w[i]>w[i+k])
def eul(m):  # coefficient list of A_m(q)=sum q^des
    c=Counter(des(p,1) for p in permutations(range(m)))
    return [c[i] for i in range(max(c)+1)] if m>0 else [1]
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
for n in range(2,10):
    perms=list(permutations(range(n)))
    for k in range(1,n):
        g=gcd(k,n); m=n//g
        G=Counter(des(p,k)-des(p,n-k) for p in perms)
        A=[1]
        for _ in range(g): A=pmul(A,eul(m-1))
        c=factorial(n)//factorial(m)**g*m**g
        assert factorial(n)%factorial(m)**g==0
        R=Counter({e+g-k:c*v for e,v in enumerate(A) if v})
        assert G==R,(n,k,G,R)
    print('n',n,'ok')
