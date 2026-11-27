# Check: for 1<=n<=N, sigma(n) | n!  <=>  not (n==3 or sigma(n) prime); and terms of A390815 are prime.
import sys
N = int(sys.argv[1])
M = 4 * N  # sigma(n) < 4n for n<=N? only for small n; factor sigma by trial division instead
sig = [0] * (N + 1)
for d in range(1, N + 1):
    for m in range(d, N + 1, d):
        sig[m] += d
def factor(x):
    f, p = {}, 2
    while p * p <= x:
        while x % p == 0:
            f[p] = f.get(p, 0) + 1; x //= p
        p += 1
    if x > 1: f[x] = f.get(x, 0) + 1
    return f
def vfact(n, q):  # Legendre
    s = 0
    while n: n //= q; s += n
    return s
bad = []
for n in range(1, N + 1):
    f = factor(sig[n])
    divides = all(vfact(n, q) >= e for q, e in f.items())
    is_prime = len(f) == 1 and list(f.values())[0] == 1
    if divides == (n == 3 or is_prime):
        bad.append(n)
    if not divides and n >= 4 and int(n**0.5)**2 != n:
        bad.append(("nonsquare", n))
print("N", N, "bad", bad[:20])
