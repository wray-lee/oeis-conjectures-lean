# Uniquely sorted permutations of length 2N+1 by first entry, from the definition of the stack-sorting map (N <= 4).
from itertools import permutations
from collections import Counter
def s(p):
    if not p: return ()
    i=p.index(max(p)); return s(p[:i])+s(p[i+1:])+(p[i],)
for N in range(0,5):
    n=2*N+1; c=Counter(s(p) for p in permutations(range(1,n+1))); r=[0]*n
    for q,m in c.items():
        if m==1: r[q[0]-1]+=1
    print(N,r,sum(r),flush=True)
