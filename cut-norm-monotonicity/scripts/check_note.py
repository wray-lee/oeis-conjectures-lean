# Independent exact check of the data printed in the paper (tables and certificate), any real t in [0,1].
import itertools, random
from fractions import Fraction as F
S=["","a","b","c","d","ab","ac","ad","bc","bd","cd","abc","abd","acd","bcd","abcd"]
T1=[[0,10,16,18],[9,15,18,18],[7,15,19,19],[7,15,19,19],[7,13,16,18],[14,18,19,19],[12,16,19,19],[16,18,18,18],[11,17,19,19],[12,16,19,19],[14,18,19,19],[14,18,19,19],[19,19,19,19],[19,19,19,19],[16,18,19,19],[19,19,19,19]]
T0=[[0,40,64,72],[32,56,69,72],[24,56,72,77],[28,60,76,77],[28,52,65,72],[56,72,77,77],[44,65,76,77],[60,68,70,72],[41,67,77,77],[44,61,72,77],[56,72,77,77],[57,72,77,77],[76,77,77,77],[72,77,77,77],[61,72,77,77],[77,77,77,77]]
VV='abcdxyz'; X3='xyz'
def w(t):
    d={}
    def s(p,v): d[frozenset(p)]=v
    s('ab',t); s('ac',2); s('bc',2); s('bd',1); s('ad',0); s('cd',0)
    for x in X3: s('a'+x,2); s('b'+x,1); s('c'+x,1); s('d'+x,2)
    for p in ('xy','xz','yz'): s(p,2)
    return d
sets=[frozenset(c) for r in range(8) for c in itertools.combinations(VV,r)]; V=frozenset(VV)
def cut(d,A): return sum(v for p,v in d.items() if len(p&A)==1)
def table(T,D): return {A: F(T[S.index(''.join(sorted(A&set('abcd'))))][len(A&set(X3))],D) for A in sets}
f1=table(T1,1); f0=table(T0,4)
for t in (F(0),F(1,3),F(1)):
    d=w(t); f={A:t*f1[A]+(1-t)*f0[A] for A in sets}
    assert f[frozenset()]==0 and all(f[A]<=f[B] for A in sets for B in sets if A<=B)
    assert all(f[A|B]+f[A&B]<=f[A]+f[B] for A in sets for B in sets)
    assert all(f[A]+f[V-A]-f[V]==cut(d,A) for A in sets); print('t',t,'f(V)',f[V],'max cut',max(cut(d,A) for A in sets))
fs=frozenset
def terms():
    P=[(p[0],p[1],(set(X3)-set(p)).pop()) for p in itertools.permutations(X3,2)]
    U=[(X3.replace(x,'')[0],X3.replace(x,'')[1],x) for x in X3]   # {y,z} unordered, x the third
    for x,y,_ in P: yield F(1,12),'c',y,'ab'+x; yield F(1,12),'b',y,'cd'+x
    for y,z,x in U:
        yield F(1,12),y,z,'abcd'; yield F(1,12),y,z,'ad'+x; yield F(1,3),y,z,'abcd'+x
        yield F(1,6),'a','d',y+z; yield F(1,3),'c',x,'ab'+y+z; yield F(1,12),'a','d','bc'+y+z; yield F(1,4),'d',x,'abc'+y+z
        yield F(1,3),'a','b','cd'+y+z; yield F(1,3),'b',x,'acd'+y+z; yield F(1,4),'a',x,'bcd'+y+z
    yield F(1,4),'a','b','xyz'; yield F(1,4),'b','d','axyz'; yield F(1,4),'a','c','bxyz'; yield F(5,4),'c','d','abxyz'; yield F(1,4),'a','d','bcxyz'
def eqs():
    for x in X3:
        yield F(1,6),'ab'+x; yield F(-1,6),'abc'+x; yield F(1,12),'ad'+x; yield F(1,6),'cd'+x; yield F(-1,6),'bcd'+x; yield F(1,6),'abcd'+x
    yield F(1,4),'abcd'
random.seed(1)
for _ in range(20):
    g={A:F(random.randint(-50,50)) for A in sets}; g[fs()]=F(0)
    I=lambda u,v,A: g[fs(A+u)]+g[fs(A+v)]-g[fs(A)]-g[fs(A+u+v)]
    lhs=sum(g[V]-g[V-{v}] for v in VV)+sum(c*I(u,v,A) for c,u,v,A in terms())
    rhs=g[V]-sum(c*(g[fs(A)]+g[V-fs(A)]-g[V]) for c,A in eqs()); assert lhs==rhs
for t in (F(0),F(1,2),F(1)): print('sum c d =',sum(c*cut(w(t),fs(A)) for c,A in eqs()),'expected',F(77,4)-t/4)
d=w(F(1)); print([(A,cut(w(F(0)),fs(A))) for A in ('abx','abcx','abcd','adx','cdx','bcdx','abcdx')], 'cut cxy',cut(d,fs('cxy')),'cut mask44 = c x y')
def tf(d):  # maximum weight of a triangle-free subgraph
    E=[p for p in d if d[p]>0]; best=0; T=[fs(c) for c in itertools.combinations(VV,3)]
    def rec(E0,wt):
        nonlocal best
        if wt<=best: return
        s=set(E0); tri=next((T_ for T_ in T if all(fs(p) in s for p in itertools.combinations(sorted(T_),2))),None)
        if tri is None: best=wt; return
        for p in itertools.combinations(sorted(tri),2): rec([e for e in E0 if e!=fs(p)],wt-d[fs(p)])
    rec(E,sum(d[e] for e in E)); return best
print('w(E)',sum(d.values()),'max triangle-free weight t=1:',tf(w(1)),' t=0:',tf(w(0)))
print('ALL OK')
