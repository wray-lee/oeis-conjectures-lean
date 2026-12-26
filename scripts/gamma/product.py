# Product formula certificate used in GammaULC.tt_cert, and the rows a!(2N-a)! [x^a] row N,
# which are the numbers A_{N+1}(a+1) of Defant, Engen, and Miller.
from fractions import Fraction as F
from math import factorial as f, comb
def ff(x,k):
    r=1
    for t in range(k): r*=x-t
    return r
def T(M,a,b,k):
    if k>M: return F(0)
    return F((-1)**(M-k)*2*f(2*k+1),f(k)**2*f(k+2)*f(M-k)*f(M+1))*F(f(2*M-2*k)*ff(a,k)*ff(b,k),f(a)*f(b))
G=lambda M,a,b,t:-t*(t+2)*T(M+1,a+2,b,t)
bad=sum((a+2)*(a+4)*T(M+1,a+2,2*M-a,k)+4*T(M,a,2*M-a,k)!=G(M,a,2*M-a,k+1)-G(M,a,2*M-a,k)
        for M in range(9) for a in range(2*M+1) for k in range(M+2))
print('certificate failures',bad)
kap=lambda i:F((-1)**i,f(i)*f(i+1))
e=[F(1)]
for m in range(1,12): e.append(-sum(kap(i)*e[m-i] for i in range(1,m+1)))
for N in range(1,8):
    n=2*N
    c=[f(a)*f(n-a)*sum(kap(i)*kap(j)*e[N-i-j]*comb(2*(N-i-j),a-2*i) for i in range(a//2+1) for j in range(N-i+1) if a-2*i<=2*(N-i-j)) for a in range(n+1)]
    print(N,[str(x) for x in c],'log-concave',all(c[a]**2>=c[a-1]*c[a+1] for a in range(1,n)))
