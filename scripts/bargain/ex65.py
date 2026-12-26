"""Independent check: affine symmetric group S~_4 (window notation), depth of a reflection=(l+1)/2; Dijkstra; find 321-avoiding w with depth<length."""
import heapq,sys
def go(n,C):
    def ell(w): # Shi's formula
        return sum(abs((w[j]-w[i])//n) for i in range(n) for j in range(i+1,n))
    ext=lambda w,i:w[(i-1)%n]+((i-1)//n)*n
    I=tuple(range(1,n+1));T=[]
    for i in range(1,n+1):
        for j in range(i+1,i+n*(C+2)):
            if (j-i)%n==0: continue
            t=list(I)
            t[i-1]=j; q,r=divmod(j-1,n); t[r]=i-q*n
            l=ell(t)
            if (l+1)//2<=C: T.append(((l+1)//2,j-i,tuple(t)))
    T=sorted(set(T));mul=lambda w,t:tuple(ext(w,x) for x in t)
    D={I:0};P={};Q=[(0,I)];done=set()
    while Q:
        c,w=heapq.heappop(Q)
        if w in done: continue
        done.add(w)
        for d,h,t in T:
            if c+d>C: break
            u=mul(w,t)
            if c+d<D.get(u,99): D[u]=c+d;P[u]=(w,t,d);heapq.heappush(Q,(c+d,u))
    def av(w): # 321-avoiding
        N=[ext(w,i) for i in range(1-3*n,4*n+1)]
        for b in range(3*n,4*n):
            if any(N[a]>N[b] for a in range(b)) and any(N[c]<N[b] for c in range(b+1,len(N))): return False
        return True
    res=sorted((ell(w),c,w) for w,c in D.items() if ell(w)>c and av(w))
    print(n,C,len(D),'321-avoiding with depth<length:',len(res))
    for l,c,w in res[:4]:
        f=[];u=w
        while u!=I: v,t,d=P[u];f.append((t,d));u=v
        print(l,c,'dis/2=',sum(abs(w[i]-i-1) for i in range(n))/2,w,f[::-1])
import ast
for a in sys.argv[1:]: go(*ast.literal_eval(a))
