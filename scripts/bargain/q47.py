# usage: python q47.py C [types]
"""Lewis-Tenner arXiv:2404.06379 Question 4.7: is ht(w)=l(w) for every w without a bad substring s s' s?
Dijkstra over products of reflections (by root height) up to cost C; report elements with ht<l that satisfy the condition."""
import sys,heapq,itertools,time
import psutil; psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
# a[i][j]: s_i(alpha_j)=alpha_j-a[i][j] alpha_i
def run(name,a,C,cap=400000):
    n=len(a);R=range(n)
    def act(i,v): # s_i on root coordinates
        c=sum(a[i][j]*v[j] for j in R)
        w=list(v);w[i]-=c;return tuple(w)
    # an element is stored as tuple of images of simple roots
    I=tuple(tuple(int(i==j) for j in R) for i in R)
    def ap(w,v): return tuple(sum(v[k]*w[k][j] for k in R) for j in R)
    def mul(w,u): return tuple(ap(w,u[i]) for i in R)  # (w u)(alpha_i)=w(u alpha_i)
    S=[tuple(act(i,I[j]) for j in R) for i in R]
    roots={I[i]:S[i] for i in R};fr=list(roots)
    while fr:
        nx=[]
        for v in fr:
            for i in R:
                x=act(i,v)
                if min(x)<0 or sum(x)>C or x in roots: continue
                roots[x]=mul(S[i],mul(roots[v],S[i]));nx.append(x)
        fr=nx
    T=sorted((sum(v),t) for v,t in roots.items())
    D={};Q=[(0,I)]
    def red(w):
        r=[]
        while True:
            for i in R:
                if min(w[i])<0: w=mul(w,S[i]);r.append(i);break
            else: return tuple(r[::-1])
    def ok(w):
        r=red(w);seen={r};st=[r]
        while st:
            x=st.pop()
            for k in range(len(x)-2):
                if x[k]==x[k+2] and a[x[k]][x[k+1]]==-1: return False
            for k in range(len(x)-1):
                if a[x[k]][x[k+1]]==0 and x[k]!=x[k+1]:
                    y=x[:k]+(x[k+1],x[k])+x[k+2:]
                    if y not in seen: seen.add(y);st.append(y)
        return r
    ce=[];cnt=0
    while Q:
        c,w=heapq.heappop(Q)
        if w in D: continue
        if len(D)>cap: C=c-1;break
        D[w]=c
        for h,t in T:
            if c+h>C: break
            u=mul(w,t)
            if u not in D: heapq.heappush(Q,(c+h,u))
    for w,c in D.items():
        r=red(w)
        if len(r)>c:
            k=ok(w)
            if k: ce.append((c,k))
        cnt+=1
    print(name,'C',C,'elements',cnt,'roots',len(T),'counterexamples',len(ce),sorted(ce,key=lambda z:len(z[1]))[:3],flush=True)
    return ce
def cart(n,E):
    a=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
    for e in E:
        i,j=e[:2];p,q=e[2:] if len(e)>2 else (1,1)
        a[i][j]=-p;a[j][i]=-q
    return a
if __name__=='__main__':
    C=int(sys.argv[1])
    L={'A4':(4,[(0,1),(1,2),(2,3)]),'D4':(4,[(0,1),(0,2),(0,3)]),'D5':(5,[(0,1),(0,2),(0,3),(3,4)]),
     'D4~':(5,[(0,1),(0,2),(0,3),(0,4)]),'star5':(6,[(0,i) for i in range(1,6)]),'E6':(6,[(0,1),(1,2),(2,3),(3,4),(2,5)]),
     'A2~':(3,[(0,1),(1,2),(2,0)]),'A3~':(4,[(0,1),(1,2),(2,3),(3,0)]),'K4':(4,list(itertools.combinations(range(4),2))),
     'tri+leaf':(4,[(0,1),(1,2),(2,0),(2,3)]),'K23':(5,[(i,j) for i in (0,1) for j in (2,3,4)]),
     'B3':(3,[(0,1,2,1),(1,2)]),'C3':(3,[(0,1,1,2),(1,2)]),'F4':(4,[(0,1),(1,2,2,1),(2,3)]),'G2':(2,[(0,1,3,1)]),'G2~':(3,[(0,1,3,1),(1,2)]),'G2~d':(3,[(0,1,1,3),(1,2)]),
     'C2~':(3,[(0,1,2,1),(1,2,1,2)]),'C2~b':(3,[(0,1,1,2),(1,2,2,1)]),'C2~m':(3,[(0,1,2,1),(1,2,2,1)]),'A1~':(2,[(0,1,2,2)]),'inf-3':(3,[(0,1,2,2),(1,2)]),'inf-inf':(3,[(0,1,2,2),(1,2,2,2)]),'inf-tri':(3,[(0,1,2,2),(1,2),(0,2)]),
     'B-star':(4,[(0,1,1,2),(0,2,1,2),(0,3,1,2)]),'B-star2':(4,[(0,1,2,1),(0,2,2,1),(0,3,2,1)]),'443tri':(3,[(0,1,1,2),(0,2,1,2),(1,2)]),'443tri2':(3,[(0,1,2,1),(0,2,2,1),(1,2)])}
    for k,(n,E) in L.items():
        if len(sys.argv)<3 or k in sys.argv[2:]: run(k,cart(n,E),C)
