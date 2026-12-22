"""Upper bounds for dim H(k, n): k! minus the rank modulo 2^31 - 1 of differences of orbit sums.

Usage: python dimensions.py PATH_TO_ORBSUM
"""
import subprocess
import sys
from math import factorial, lcm

PRIME = 2**31 - 1
# (k, n, number of sampled orbits)
CASES = [(3, 3, 5), (3, 4, 40), (3, 5, 60), (3, 6, 80), (3, 7, 60),
         (4, 4, 40), (4, 5, 60), (4, 6, 200), (4, 7, 200), (4, 8, 120),
         (5, 5, 60), (5, 6, 400), (5, 7, 400), (5, 8, 600), (5, 9, 400), (5, 10, 220)]


def rank(rows):
    rows = [[x % PRIME for x in r] for r in rows]
    rk = 0
    for c in range(len(rows[0])):
        i = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if i is None:
            continue
        rows[rk], rows[i] = rows[i], rows[rk]
        inv = pow(rows[rk][c], -1, PRIME)
        rows[rk] = [x * inv % PRIME for x in rows[rk]]
        for j in range(rk + 1, len(rows)):
            f = rows[j][c]
            if f:
                rows[j] = [(x - f * y) % PRIME for x, y in zip(rows[j], rows[rk])]
        rk += 1
        if rk == len(rows):
            break
    return rk


exe = sys.argv[1]
for k, n, orbits in CASES:
    out = subprocess.run([exe, str(n), str(k), str(orbits), "11"], capture_output=True,
                         text=True, check=True).stdout
    rows = [list(map(int, line.split())) for line in out.splitlines()]
    r = rank([[a - b for a, b in zip(row, rows[0])] for row in rows[1:]])
    total = factorial(n) // lcm(*range(1, n + 1))
    print(f"k={k} n={n}: dim <= {factorial(k) - r}, rank {r}, number of orbits {total}", flush=True)
