"""Independent check of the closed formula for type C heights of signed permutations (Dijkstra on the whole group)."""
import heapq
for n in (2,3,4,5):
    R=[]
    for i in range(1,n+1):
        R.append((2*i-1,i,-i))
        for j in range(i+1,n+1): R+= [(j-i,i,j),(i+j-1,i,-j)]
    D={};Q=[(0,tuple(range(1,n+1)))]
    while Q:
        c,w=heapq.heappop(Q)
        if w in D: continue
        D[w]=c
        for h,x,y in R:
            v=list(w); s=1 if y>0 else -1; y=abs(y)
            if x==y: v[x-1]=-v[x-1]
            else: v[x-1],v[y-1]=s*w[y-1],s*w[x-1]
            v=tuple(v)
            if v not in D: heapq.heappush(Q,(c+h,v))
    bad=0
    for w,c in D.items():
        dis=sum(abs(w[i]-i-1) for i in range(n)); neg=sum(v<0 for v in w)
        o=sum(1 for j in range(1,n) if all(abs(v)<=j for v in w[:j]) and sum(v<0 for v in w[j:])%2)
        bad+= 2*c!=dis-2*(neg//2)+2*o
    print(n,len(D),'bad',bad,'max',max(D.values()))
