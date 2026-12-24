"""Vectorized smallchar.py. usage: python smallchar2.py k n mask D rmax workers [maxrows]
Characters prod w^(a_z L_z), w of order D, the order of w^(a_z) divides the modulus m_z, sum a_z = 0 mod D.
Works mod a prime p < 2^31 with p = 1 mod 5040, so a rank is a lower bound for the true rank (kernel dim: upper bound).
Rows are added in random order for each r; stops at the proved lower bound k for the mask 0..01.
"""
import sys, itertools, threading, time, os, random
from math import gcd, factorial
from multiprocessing import Pool
import numpy as np, psutil
P = 5040 * 426000 + 1
while any(P % q == 0 for q in range(2, 47000)): P += 5040
assert P < 2**31

def low():
    psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
    par = psutil.Process(os.getppid())
    def w():
        while par.is_running(): time.sleep(2)
        os._exit(1)
    threading.Thread(target=w, daemon=True).start()

def root(d):
    assert (P - 1) % d == 0, d
    return next(w for g in range(2, 99) for w in [pow(g, (P - 1) // d, P)]
                if all(pow(w, d // q, P) != 1 for q in range(2, d + 1) if d % q == 0))

GAPS = {}
def gaps(j, s, B):                                   # compositions of s into j+1 parts, sorted by code
    if (j, s) not in GAPS:
        rows = [[b - a - 1 for a, b in zip((-1,) + c, c + (s + j,))] for c in itertools.combinations(range(s + j), j)]
        g = np.array(rows, dtype=np.int64).reshape(-1, j + 1)
        c = g @ (B ** np.arange(j + 1, dtype=np.int64)); o = np.argsort(c)
        GAPS[j, s] = g[o], c[o]
    return GAPS[j, s]

def row(a):
    k, n, mask, D, chi = a
    w = root(D); chi = dict(chi); B = n + 1
    W = [factorial(k) // factorial(k) if j == 0 else 1 for j in range(k + 1)]
    for j in range(1, k + 1): W[j] = W[j - 1] * j     # j-letter words, leading rank most significant
    st = {0: np.ones((1, 1), dtype=np.int64)}
    for m in range(1, n + 1):
        e = chi.get(m, 0); N = m - 1
        cw = np.array([pow(w, e * l % D, P) for l in range(m)], dtype=np.int64)
        pre = np.concatenate([[0], np.cumsum(cw) % P])
        new = {j: np.zeros((W[j], len(gaps(j, m - j, B)[1])), dtype=np.int64)
               for j in range(max(0, k - (n - m)), min(k, m) + 1)}
        for j, A in st.items():
            g, c = gaps(j, N - j, B); pw = [B ** i for i in range(j + 2)]
            forced = 0 < j < k and mask[k - 1 - j] == '1'
            b = np.zeros(len(g), dtype=np.int64)
            for i in range(j + 1):
                gi = g[:, i]
                if not forced and j in new:
                    t = np.searchsorted(gaps(j, m - j, B)[1], c + pw[i])
                    new[j][:, t] = (new[j][:, t] + A * ((pre[b + gi + 1] - pre[b]) % P)) % P
                if j + 1 in new:
                    codes = gaps(j + 1, N - j, B)[1]
                    lowpart = c % pw[i]; high = c // pw[i + 1] * pw[i + 1] * B
                    for x in range(int(gi.max()) + 1):
                        s = np.nonzero(gi >= x)[0]
                        t = np.searchsorted(codes, lowpart[s] + x * pw[i] + (gi[s] - x) * pw[i + 1] + high[s])
                        tgt = new[j + 1][i * W[j]:(i + 1) * W[j]]
                        tgt[:, t] = (tgt[:, t] + A[:, s] * cw[b[s] + x]) % P
                b = b + gi + 1
        st = new
    return (st[k].sum(axis=1) % P).tolist()

class Rank:
    def __init__(s, tot): s.M = np.zeros((0, tot), dtype=np.int64); s.piv = []
    def add(s, r):
        r = np.array(r, dtype=np.int64)
        for q, p in enumerate(s.piv):
            if r[p]: r = (r - r[p] * s.M[q]) % P
        nz = np.nonzero(r)[0]
        if len(nz):
            s.piv.append(int(nz[0])); s.M = np.vstack([s.M, r * pow(int(r[nz[0]]), P - 2, P) % P])

if __name__ == '__main__':
    k, n, mask, D, rmax, nw = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    cap = int(sys.argv[7]) if len(sys.argv) > 7 else 10**9
    assert len(mask) == k - 1 and set(mask) <= {'0', '1'}
    if k <= 4:                                       # check against the dictionary version (different prime: compare ranks)
        import smallchar as old
        js = [(k, 10, mask, 3, c) for c in [((3, 1), (6, 2)), ((3, 1), (6, 1), (9, 1)), ((6, 2), (9, 1))]]
        old.P = P
        for q in js: assert row(q) == old.row(q), q
        print('check against smallchar.py ok', flush=True)
    rk = Rank(factorial(k)); t0 = time.time(); random.seed(1)
    with Pool(nw, initializer=low) as pool:
        for r in range(2, rmax + 1):
            jobs = [(k, n, mask, D, tuple(zip(z, a))) for z in itertools.combinations(range(1, n + 1), r)
                    for a in itertools.product(*[[a for a in range(1, D) if m % (D // gcd(a, D)) == 0] for m in z])
                    if sum(a) % D == 0]
            tot = len(jobs); random.shuffle(jobs); jobs = jobs[:cap]
            for x in pool.imap_unordered(row, jobs, 1): rk.add(x)
            dim = factorial(k) - len(rk.piv)
            print(f'k={k} n={n} mask={mask} D={D} r={r} rows={len(jobs)}/{tot} kernel dim<={dim} t={time.time()-t0:.0f}s '
                  f'rss={psutil.Process().memory_info().rss/2**30:.2f}', flush=True)
            if mask == '0' * (k - 2) + '1':
                assert dim >= k, 'below the proved lower bound'
                if dim == k: break
