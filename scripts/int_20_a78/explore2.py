# (1) mod (2, Phi9) with derivative: periodicity of (P_N, P_N') state; nonvanishing claims.
# (2) gamma_k mod small primes.
import psutil
psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
from explore import pmul, padd, pmod, mono, PHI9, PHI3

def red2(a, m):
    return [x % 2 for x in pmod(a, m)]

def deriv(a):
    return [i*a[i] for i in range(1, len(a))] or [0]

def run_mod2(Nmax):
    m = PHI9
    # exact integer P_N and P_N' polynomials reduced mod (2, Phi9) on the fly:
    # P_N = A P_{N-1} - B P_{N-3};  P_N' = A' P_{N-1} + A P'_{N-1} - B' P_{N-3} - B P'_{N-3}
    P0 = [1]; P1 = [1,1,1]; P2 = pmul([1,1,1],[1,0,1,0,1])
    P = [red2(p, m) for p in (P0, P1, P2)]
    D = [red2(deriv(p), m) for p in (P0, P1, P2)]
    for N in range(3, Nmax+1):
        A = padd(padd([1], mono(N)), mono(2*N)); B = padd(mono(N), mono(2*N))
        dA = deriv(A); dB = deriv(B)
        p = padd(pmul(A, P[N-1]), pmul(B, P[N-3]), -1)
        d = padd(padd(pmul(dA, P[N-1]), pmul(A, D[N-1])), padd(pmul(dB, P[N-3]), pmul(B, D[N-3])), -1)
        P.append(red2(p, m)); D.append(red2(d, m))
    return P, D

P, D = run_mod2(700)
bad = []
for N in range(len(P)):
    z = not any(P[N]); dz = not any(D[N])
    if (N % 9 == 7) != z: bad.append(('P', N))
    if N % 9 == 7 and dz: bad.append(('D', N))
print('bad', bad[:20], len(bad))
# find eventual period of state (P_{N},P_{N-1},P_{N-2},D_{N},D_{N-1},D_{N-2}) together with N mod 18
seen = {}
for N in range(2, len(P)):
    key = (N % 18, tuple(map(tuple, P[N-2:N+1])), tuple(map(tuple, D[N-2:N+1])))
    if key in seen:
        print('state repeat: mu', seen[key], 'lambda', N - seen[key]); break
    seen[key] = N
