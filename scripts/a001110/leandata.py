"""Choose the Lean certificate for A001110: a set of odd ranks R (all <= ZMAX) and the primes p < PMAX whose rank lies in R,
minimizing N = lcm(R) subject to prod (1 + 1/p + 1/p^2) > 2 (exact rational). Prints Lean-ready data and an exact re-check:
s(z) % p == 0 for every (p, z), N % z == 0, 2*D < prod(1+p+p^2) with D = prod p^2, and every p prime."""
import math
from fractions import Fraction
from itertools import combinations
import psutil
from sympy import primerange, isprime

psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
ZMAX, PMAX = 27, 200000
S = [0, 1]
for _ in range(ZMAX + 2): S.append(6 * S[-1] - S[-2])


def rank(p):
    a, b, n = 0, 1, 1
    while b % p:
        a, b = b, (6 * b - a) % p; n += 1
        if n > ZMAX: return None
    return n


by_z = {}
for p in primerange(3, PMAX):
    z = rank(p)
    if z and z % 2: by_z.setdefault(z, []).append(p)
zs = sorted(by_z)
print("odd ranks available:", {z: by_z[z] for z in zs})
best = None
for r in range(1, len(zs) + 1):
    for R in combinations(zs, r):
        N = 1
        for z in R: N = N * z // math.gcd(N, z)
        if best and N >= best[0]: continue
        # all primes whose rank divides N count (not only those in R)
        used = [(p, z) for z in zs if N % z == 0 for p in by_z[z]]
        f = Fraction(1)
        for p, _ in used: f *= Fraction(p * p + p + 1, p * p)
        if f > 2: best = (N, used, f)
N, used, f = best
D = 1; Sig = 1
for p, _ in used: D *= p * p; Sig *= 1 + p + p * p
assert all(S[z] % p == 0 for p, z in used) and all(N % z == 0 for _, z in used) and 2 * D < Sig and all(isprime(p) for p, _ in used)
assert N % 2 == 1
print("N =", N, "k =", (N - 1) // 2, "primes:", len(used), "bound", float(f))
print("LEAN_PZ := [" + ", ".join(f"({p}, {z})" for p, z in used) + "]")
