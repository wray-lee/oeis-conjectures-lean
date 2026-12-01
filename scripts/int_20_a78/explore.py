# Explore P_N mod Phi9 (Z^6 coords) and mod Phi3^k to design Lean certificates.
import sys, psutil
psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)

def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i+j] += x*y
    return r

def padd(a, b, s=1):
    n = max(len(a), len(b)); r = [0]*n
    for i, x in enumerate(a): r[i] += x
    for i, y in enumerate(b): r[i] += s*y
    return r

def pmod(a, m):  # m monic
    a = a[:]; dm = len(m)-1
    for i in range(len(a)-1, dm-1, -1):
        c = a[i]
        if c:
            for j in range(dm+1):
                a[i-dm+j] -= c*m[j]
    r = a[:dm] + [0]*max(0, dm-len(a))
    return r

def mono(n): return [0]*n + [1]

PHI9 = [1,0,0,1,0,0,1]
PHI3 = [1,1,1]

def P_list(Nmax, m):
    P = [[1], [1,1,1], pmul([1,1,1],[1,0,1,0,1])]
    P = [pmod(p, m) for p in P]
    for N in range(3, Nmax+1):
        A = pmod(padd(padd([1], mono(N)), mono(2*N)), m)
        B = pmod(padd(mono(N), mono(2*N)), m)
        P.append(pmod(padd(pmul(A, P[N-1]), pmul(B, P[N-3]), -1), m))
    return P

if __name__ == '__main__':
    P = P_list(90, PHI9)
    for N in range(0, 90):
        print(N, N % 9, P[N])
