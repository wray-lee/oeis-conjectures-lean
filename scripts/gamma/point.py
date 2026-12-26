# Pointwise inequality of GammaULC.point: exact check for n < 46, and the numerator of its rational form
# after j = i+p, a = j+q, b = a+r (all coefficients are positive).  Needs sympy.
from fractions import Fraction as F
from math import comb
from sympy import symbols,together,fraction,factor,Poly,expand,cancel
C=lambda n,k: comb(n,k) if 0<=k<=n else 0
bad=0;cnt=0
for n in range(2,46):
    t=lambda a,k: F(C(a,k)*C(n-a,k),comb(n-k,k)) if 0<=2*k<=n else F(0)
    for a in range(1,n//2+1):
        b=n-a
        for i in range(a+3):
            for j in range(a+3):
                if n-i-j+2<=0: continue
                l=2*t(a,i)*t(a,j)-t(a-1,i)*t(a+1,j)-t(a-1,j)*t(a+1,i)
                r=F(b+1,a)*((j-i+1)*t(a,i-1)*t(a,j)+(i-j+1)*t(a,i)*t(a,j-1))/(n-i-j+2)
                cnt+=1; bad+=l<r
print('P cases',cnt,'bad',bad)
i,p,q,r=symbols('i p q r')
j=i+p;a=j+q;b=a+r;n=a+b
R1=lambda k:(b+1)*(a-k)/(a*(b+1-k)); R2=lambda k:(a+1)*(b-k)/(b*(a+1-k)); e=lambda k:k*(n-2*k+2)*(n-2*k+1)/((n-k+1)*(a-k+1)*(b-k+1))
D=2-R1(i)*R2(j)-R1(j)*R2(i)-(b+1)/a*((j-i+1)*e(i)+(i-j+1)*e(j))/(n-i-j+2)
N,De=fraction(factor(together(D)))
P=Poly(expand(N),i,p,q,r); print('den',De); print('terms',len(P.coeffs()),'min coeff',min(P.coeffs()),'degree',P.total_degree()); 
ng=[(m,c) for m,c in P.terms() if c<0]; print('neg',ng[:20]); print(factor(N) if len(P.coeffs())<400 else '')
