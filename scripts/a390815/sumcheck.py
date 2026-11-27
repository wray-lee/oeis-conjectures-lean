# For non-prime-power n, list n where sum over prime-power components of sigma(p^e) exceeds n.
import sys
N = int(sys.argv[1])
spf = list(range(N + 1))
for i in range(2, int(N**0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, N + 1, i):
            if spf[j] == j: spf[j] = i
bad = []
for n in range(2, N + 1):
    m, comps = n, []
    while m > 1:
        p, q = spf[m], 1
        while m % p == 0: m //= p; q *= p
        comps.append((p, q))
    if len(comps) < 2: continue
    s = sum((q * p - 1) // (p - 1) for p, q in comps)
    if s > n: bad.append(n)
print("exceptions:", bad)
