# Theorem A: gamma ultra log-concave of order n => h = sum gamma_k x^k (1+x)^(n-2k) ultra log-concave of order n.
# Random exact test; the hypothesis with order n+1 or n+2 does not suffice.
import random
from fractions import Fraction as F
from math import factorial as f, comb
def h(g,n): return [sum(g[k]*comb(n-2*k,a-k) for k in range(min(a,n-a)+1)) for a in range(n+1)]
def ulc(v,m): 
    w=[F(x)*f(i)*f(m-i) for i,x in enumerate(v)]
    return all(w[i]**2>=w[i-1]*w[i+1] for i in range(1,len(w)-1))
def rnd(K,m):
    r=F(random.randint(1,400),random.randint(1,40)); V=[F(1)]
    for _ in range(K):
        V.append(V[-1]*r)
        if random.random()<.5: r*=F(random.randint(1,10),10)
    lo=random.randint(0,K) if random.random()<.3 else 0
    return [F(0) if i<lo else V[i]/(f(i)*f(m-i)) for i in range(K+1)]
random.seed(5)
for d in (0,1,2):
    bad=0;ex=None
    for t in range(6000):
        n=random.randint(2,16); g=rnd(n//2,n+d)
        if not ulc(h(g,n),n): bad+=1; ex=ex or (n,[str(x) for x in g])
    print('gamma in ULC(n+%d): h not ULC(n) in'%d,bad,'of 6000',ex)
