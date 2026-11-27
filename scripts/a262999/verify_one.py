"""Independent check (sympy.primepi, no shared code with search.c): list all (k, m) with
n = pi(k(k+1)/2) + pi(m^2). Usage: python verify_one.py n [n ...]"""
import sys

from sympy import primepi


def reps(n):
    tri = []  # pi(T_k) for k >= 1 until it exceeds n
    k = 1
    while True:
        v = int(primepi(k * (k + 1) // 2))
        if v > n:
            break
        tri.append((v, k))
        k += 1
    by_val = {}
    for v, k in tri:
        by_val.setdefault(v, []).append(k)
    out, m = [], 1
    while True:
        s = int(primepi(m * m))
        if s > n:
            break
        for k in by_val.get(n - s, []):
            out.append((k, m))
        m += 1
    return out


for n in map(int, sys.argv[1:]):
    r = reps(n)
    print(n, len(r), r)
