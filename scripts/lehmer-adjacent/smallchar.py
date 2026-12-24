"""Exact rank test: which kernel is cut out by characters of small fixed order d?

usage: python smallchar.py k n mask d1,d2,... rmax workers
Row for a character prod w^(a_z L_z) (d | m_z for all z used, sum a_z = 0 mod d): (E[occ_pi * chi])_pi, computed exactly
mod a prime p = 1 mod 60 by building the permutation from right to left. Prints k! - rank for growing numbers r of positions.
A homomesic combination is in the kernel of every row plus the constant, so kernel dim >= dim H (the constant is in it).
"""
import sys, itertools, threading, time, os
from multiprocessing import Pool
import psutil
P = 60 * (2**55) + 1
while any(pow(b, P - 1, P) != 1 for b in (2, 3, 5, 7, 11, 13)) or any(P % q == 0 for q in range(3, 2000, 2)): P += 60

def low():
    psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
    par = psutil.Process(os.getppid())
    def w():
        while par.is_running(): time.sleep(2)
        os._exit(1)
    threading.Thread(target=w, daemon=True).start()

def root(d):
    assert (P - 1) % d == 0, d            # otherwise there is no d-th root of unity
    g = 2
    while True:
        w = pow(g, (P - 1) // d, P)
        if all(pow(w, d // q, P) != 1 for q in range(2, d + 1) if d % q == 0): return w
        g += 1

def row(a):
    k, n, mask, d, chi = a
    w = root(d); chi = dict(chi)                    # chi: modulus m -> exponent
    st = {((), (0,), False): 1}                     # word of ranks (leftmost first), gaps, forced
    for m in range(1, n + 1):                       # new leftmost letter, m possible ranks
        e = chi.get(m, 0)
        cw = [pow(w, e * l % d, P) for l in range(m)]
        pre = [0]
        for c in cw: pre.append((pre[-1] + c) % P)
        new = {}
        for (wd, g, forced), v in st.items():
            j = len(wd); b = 0
            for i in range(j + 1):
                if not forced:
                    c = (pre[b + g[i] + 1] - pre[b]) % P
                    if c:
                        key = (wd, g[:i] + (g[i] + 1,) + g[i+1:], False)
                        new[key] = (new.get(key, 0) + v * c) % P
                if j < k:
                    nf = j + 1 < k and mask[k - 2 - j] == '1'   # adjacency between letters k-2-j and k-1-j
                    for x in range(g[i] + 1):
                        key = ((i,) + wd, g[:i] + (x, g[i] - x) + g[i+1:], nf)
                        new[key] = (new.get(key, 0) + v * cw[b + x]) % P
                b += g[i] + 1
        left = n - m
        st = {s: v for s, v in new.items() if v and len(s[0]) + left >= k}
    out = {}
    for (wd, g, f), v in st.items():
        if len(wd) == k: out[wd] = (out.get(wd, 0) + v) % P
    return [out.get(wd, 0) for wd in words(k)]

def words(k): return list(itertools.product(*[range(k - i) for i in range(k)]))

class Rank:
    def __init__(s): s.b = {}
    def add(s, r):
        r = r[:]
        for i in range(len(r)):
            if r[i]:
                if i in s.b:
                    c = r[i]; r = [(x - c * y) % P for x, y in zip(r, s.b[i])]
                else:
                    inv = pow(r[i], P - 2, P); s.b[i] = [x * inv % P for x in r]; return

if __name__ == '__main__':
    k, n, mask, ds, rmax, nw = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
    assert len(mask) == k - 1 and set(mask) <= {'0', '1'}
    # self-check: trivial character gives n!/k! * #placements for every pattern (all patterns equally likely)
    t = row((k, n, mask, 2, ())); assert len(set(t)) == 1 and t[0]
    rk = Rank(); tot = len(words(k))
    with Pool(nw, initializer=low) as pool:
        for r in range(2, rmax + 1):
            for d in map(int, ds.split(',')):
                ms = [m for m in range(1, n + 1) if m % d == 0]
                jobs = [(k, n, mask, d, tuple(zip(z, a))) for z in itertools.combinations(ms, r)
                        for a in itertools.product(range(1, d), repeat=r) if sum(a) % d == 0]
                for x in pool.imap_unordered(row, jobs, 1): rk.add(x)
                print(f'k={k} n={n} mask={mask} r={r} d={d} rows={len(jobs)} kernel dim={tot - len(rk.b)}', flush=True)
                assert tot - len(rk.b) >= k or mask != '0' * (k - 2) + '1', 'below the proved lower bound'
