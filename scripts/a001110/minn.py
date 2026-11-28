"""Search the smallest odd n (smooth, prime factors <= 31) whose lower bound prod_{p: z(p) | n, p < 2e5} (1+1/p+1/p^2) exceeds 2.
That bound is rigorous: p | s(n) iff z(p) | n, and p^2 | a(n) = s(n)^2 gives sigma(a)/a >= sigma(D)/D for D = prod p^2 | a.
Then verify exactly for the best n: compute s(n) mod p for the used primes (fast doubling) and the exact rational sigma(D)/D."""
import math
from fractions import Fraction
from itertools import product
import psutil
from sympy import primerange

psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)


def rank(p):
    a, b, n = 0, 1, 1
    while b % p:
        a, b = b, (6 * b - a) % p
        n += 1
        if n > 4 * p + 10: return None
    return n


Z = {}
for p in primerange(3, 200000):
    z = rank(p)
    if z and z % 2: Z.setdefault(z, []).append(p)
zs = sorted(Z)


def bound(n):
    f = 1.0
    for z in zs:
        if z > n: break
        if n % z == 0:
            for p in Z[z]: f *= 1 + 1 / p + 1 / p ** 2
    return f


best = None
P = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
E = [5, 3, 2, 2, 1, 1, 1, 1, 1, 1]
for ex in product(*[range(e + 1) for e in E]):
    n = 1
    for p, e in zip(P, ex): n *= p ** e
    if best and n >= best[0]: continue
    if bound(n) > 2: best = (n, ex)
n = best[0]
print("smallest smooth odd n found:", n, "factorization exps", dict(zip(P, best[1])), "float bound", bound(n))


def s_mod(n, m):  # s(n) mod m via 2x2 matrix power [[6,-1],[1,0]]
    def mul(A, B): return [[(A[0][0]*B[0][0]+A[0][1]*B[1][0]) % m, (A[0][0]*B[0][1]+A[0][1]*B[1][1]) % m],
                           [(A[1][0]*B[0][0]+A[1][1]*B[1][0]) % m, (A[1][0]*B[0][1]+A[1][1]*B[1][1]) % m]]
    R = [[1, 0], [0, 1]]; M = [[6 % m, (-1) % m], [1, 0]]
    while n:
        if n & 1: R = mul(R, M)
        M = mul(M, M); n >>= 1
    return R[1][0]  # (M^n)[1][0] = s(n) with s0=0, s1=1


used = [p for z in zs if z <= n and n % z == 0 for p in Z[z]]
assert all(s_mod(n, p) == 0 for p in used)
D_ab = Fraction(1)
for p in used: D_ab *= Fraction(1 + p + p * p, p * p)
print("primes used:", len(used), "exact sigma(D)/D =", float(D_ab), "> 2:", D_ab > 2, "k =", (n - 1) // 2)
