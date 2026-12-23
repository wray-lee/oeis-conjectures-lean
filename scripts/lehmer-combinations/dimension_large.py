"""Upper bound for dim H(k, n) from many orbits, with the orbit sums stored in chunks.

Usage: python dimension_large.py PATH_TO_ORBSUM k n chunks orbits_per_chunk processes OUTPUT_DIR
For k = 6, n = 12 use 18 chunks of 60 orbits; for k = 7, n = 14 use 176 chunks of 31 orbits
(about an hour on 16 processes). A finished chunk is not computed again. The rank is taken modulo
a prime below 2^26, so it is a lower bound for the rank over the rationals.
"""
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from math import factorial

import numpy as np

PRIME = 33554393


def rank(a):
    a, r = a % PRIME, 0
    for c in range(a.shape[1]):
        nz = np.nonzero(a[r:, c])[0]
        if not len(nz):
            continue
        i = r + nz[0]
        if i != r:
            a[[r, i]] = a[[i, r]]
        a[r, c:] = a[r, c:] * pow(int(a[r, c]), -1, PRIME) % PRIME
        rows = r + 1 + np.nonzero(a[r + 1:, c])[0]
        for s in range(0, len(rows), 512):
            j = rows[s:s + 512]
            a[j, c:] = (a[j, c:] - a[j, c][:, None] * a[r, c:]) % PRIME
        r += 1
        if r == len(a):
            break
    return r


exe, out = os.path.abspath(sys.argv[1]), sys.argv[7]
k, n, chunks, per, procs = map(int, sys.argv[2:7])
os.makedirs(out, exist_ok=True)


def chunk(s):
    name = os.path.join(out, f"{k}_{n}_{per}_{s}.npy")
    if not os.path.exists(name):
        text = subprocess.run([exe, str(n), str(k), str(per), str(5000 + s)],
                              capture_output=True, text=True, check=True).stdout
        np.save(name, np.array([[int(x) for x in l.split()] for l in text.splitlines()], dtype=np.int64))
    return np.load(name)


with ThreadPoolExecutor(procs) as ex:
    rows = np.unique(np.concatenate(list(ex.map(chunk, range(chunks)))), axis=0)
r = rank(rows[1:] - rows[0])
print(f"k={k} n={n}: {len(rows)} orbits, rank {r}, dim <= {factorial(k) - r}")
