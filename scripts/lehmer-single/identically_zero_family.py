"""The identically zero family: mask 1...101, k = 3 mod 4.

For mask 1...101 the count S(m) of the first script can vanish
identically in m. This happens exactly for the patterns counted here
(family tuples (v2, v3, v4) with P = R = 0 at K = k+1). Write chi for
(-1)^(L_{n-2}+L_{n-6}); the chi-weighted count is affine in m for m >= 3,
    S'(m) = S'(3) + (m-3) * rho,   |S'(3)| <= 7,
and rho depends only on (v3, v4). Two polynomial identities are checked
symbolically by direct insertion counting (table below), for v3 < v4:
  rho * K(K+1)(K+2)(K+3) = -(2/3)(K-v4)(6K^2 v3 - 5K^2 v4 - 12K v3^2
      + 18K v3 + 10K v4^2 - 15K v4 + 8 v3^3 - 12 v3^2 + 16 v3
      - 6 v4^3 + 12 v4^2 - 12 v4),
and on the subfamily v4 = 2 v3 (from R = 0),
  rho * K(K+1)(K+2)(K+3) = -(8/3) c (K-2c)(K-2c+1)(K-5c+2),  c = v3.
So rho = 0 iff K = 5c - 2. The second character (-1)^(L_{n-2}+L_{n-8})
has slope rho8 with rho8 * prod(K+i, i<6) =
(64/5) c^2 (c-1)(2c-1)(3c-2)(3c-1) on K = 5c-2, positive for c >= 2;
the check 1/rho8 <= 116 for c >= 6 is verified below as a polynomial
inequality after the shift c = 6 + t (all coefficients nonnegative).

For 19 <= k <= 55 (k = 3 mod 4), rho nonzero: every m with
|rho| (m-3) <= 7 is <= 3 + 7/min|rho|, and the admissible m in that
range (integrality condition) are checked to be none.

For k = 7, 11, 15 every pattern in the family is checked individually:
all roots m >= 1 of S'(m) = 0 are listed, none is admissible except the
four k = 7, n = 9 patterns (m = 2), for which the second character
(-1)^(L_{n-4}+L_{n-6}) sum over S_9 is 100, nonzero. The k = 7, n = 9
sums are recomputed by full enumeration over S_9 below.

Usage: python identically_zero_family.py
"""
import itertools
import math
import os
import sys
import threading
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache

import numpy as np
import sympy as sp

try:
    import psutil

    psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
except Exception:
    psutil = None


def _worker_init(parent_pid):
    if psutil is not None:
        try:
            psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
        except Exception:
            pass

    def watch():
        while True:
            time.sleep(5)
            try:
                p = psutil.Process(parent_pid) if psutil is not None else None
            except Exception:
                p = None
            if p is None:
                os._exit(1)

    threading.Thread(target=watch, daemon=True).start()


# ----- character coefficients for (-1)^(L_{n-2}+L_{n-D}), exact -----
@lru_cache(None)
def _q(a, b, r):
    if r < 0:
        return 0
    c = [1] + [0] * r
    for _ in range(b):
        for j in range(1, r + 1):
            c[j] += c[j - 1]
    for _ in range(a):
        for j in range(1, r + 1):
            c[j] -= c[j - 1]
    return c[r]


def coef(k, T, D=6):
    """T: dict offset (0 = position n-D) -> matched value. Returns
    k! * E[sign; pattern] for character (-1)^(L_{n-2}+L_{n-D})."""
    fr = [o for o in range(D) if o not in T]
    A, Bp = D - 2, D - 1
    if A in fr and Bp in fr:
        return Fraction(0)
    sp_offs = [o for o in (A, Bp) if o in fr]
    pf = 0 in fr
    r = len(fr) - len(sp_offs) - pf
    tot = 0
    tv = [(o, v) for o, v in T.items() if o != 0]
    for g in (range(k + 1) if pf else [None]):
        pk = g + 0.5 if pf else T[0]
        for h in (range(k + 1) if sp_offs else [None]):
            subs = [None]
            if sp_offs:
                subs = [0.25, 0.75] if (pf and h == g) else [0.5]
            for x in subs:
                sk = None if x is None else h + x
                below = sum(v < pk for o, v in tv) + (sk is not None and sk < pk)
                a_ = T.get(A, sk)
                b_ = T.get(Bp, sk)
                s = (-1) ** (below + (b_ < a_))
                lo = sum(1 for v in range(1, k + 1) if v < pk) + (sk is not None and sk < pk) + 1
                N = k + (sk is not None) + pf
                tot += s * _q(lo, N + 1 - lo, r) * math.factorial(r)
    return Fraction(tot * math.factorial(k), math.factorial(k + len(fr)))


def total(k, v, n, D=6):
    """k! * sum over placements of the character coefficient, for mask
    1...101 (blocks of sizes k-2 and 2)."""
    s = Fraction(0)
    L = len(v)
    for last in (n - 1, n - 2):
        st = last - 1
        for e in range(k - 3, st):
            T = {}
            for j in range(L - 2):
                pos = e - j
                if pos >= n - D and pos >= 0 and j < k - 2:
                    T[pos - (n - D)] = v[L - 3 - j]
            T[st - (n - D)] = v[-2]
            T[last - (n - D)] = v[-1]
            s += coef(k, T, D)
    return s


def rho(k, c, d):
    """Slope rho(K, v3=c, v4=d) from the closed form, exact Fraction."""
    K = k + 1
    N = K * (K + 1) * (K + 2) * (K + 3)
    if c < d:
        x = -2 * (d - K) * (6 * K**2 * c - 5 * K**2 * d - 12 * K * c**2
                            + 18 * K * c + 10 * K * d**2 - 15 * K * d
                            + 8 * c**3 - 12 * c**2 + 16 * c
                            - 6 * d**3 + 12 * d**2 - 12 * d)
    else:
        x = -2 * d * (-K**3 + 6 * K**2 * c - 3 * K**2 * d - 3 * K**2
                      - 12 * K * c**2 - 6 * K * c + 8 * K * d**2 + 9 * K * d
                      - 4 * K + 8 * c**3 + 12 * c**2 + 16 * c
                      - 6 * d**3 - 12 * d**2 - 12 * d)
    return Fraction(x, 3 * N)


def fam(k):
    """(v2, v3, v4) triples that can occur in the identically zero family."""
    K = k + 1
    out = []
    for d in range(1, k + 1):
        cs = ([d // 2] if d % 2 == 0 else []) + ([(K + d) // 2] if (K + d) % 2 == 0 else [])
        for c in cs:
            if c == d or not 1 <= c <= k:
                continue
            if (c == d // 2) != (c < d) and c < d:
                continue
            for v2 in range(1, k + 1):
                if v2 in (c, d):
                    continue
                val = K - v2 - abs(v2 - d) if c < d else v2 - abs(v2 - d)
                if 2 * abs(val) == K:
                    out.append((v2, c, d))
    return out


def admissible(k, M):
    """All m in 1..M passing the integrality condition for B = 2 (mask
    1...101 has two blocks), vectorized p-adic test."""
    m = np.arange(1, M + 1, dtype=np.int64)
    ok = np.ones(M, bool)
    for p in [p for p in range(2, k + 1) if all(p % q for q in range(2, p))]:
        need = 0
        t = k
        while t:
            t //= p
            need += t
        have = np.zeros(M, np.int64)
        q = p
        while q <= M + k:
            have += (m + k >= q)
            q *= p
        for off in (2, 1):
            x = m + off
            q = p
            while q <= M + 2:
                have += (x % q == 0)
                q *= p
        if p == 2:
            have -= 1
        ok &= have >= need
    return m[ok]


# ----- symbolic slope identities by direct insertion counting -----
def _sign_table(D, less=True):
    nf = D - 2
    out = {}
    for t1 in range(nf + 1):
        for t2 in range(nf + 1 - t1):
            t3 = nf - t1 - t2
            tot = [0, 0]
            slots = [1] * t1 + [3] * t2 + [5] * t3
            v3, v4 = (250, 450) if less else (450, 250)
            keys = [{1: 100, 3: 300, 5: 500}[s] + i for i, s in enumerate(slots)]
            for pm in itertools.permutations(keys):
                p, oth = pm[0], pm[1:]
                b = sum(z < p for z in oth) + (v3 < p) + (v4 < p)
                tot[0] += (-1) ** (b + (v4 < v3))
                tot[1] += (-1) ** (b + (oth[-1] < v4))
            out[(t1, t2, t3)] = (tot[0], tot[1])
    return out


def _slope_poly(D, less=True):
    c, K = sp.symbols('c K')
    x, y = sp.symbols('v3 v4')
    lo, hi = (x, y) if less else (y, x)
    bn = lambda z, t: sp.prod([z + i for i in range(t)]) / sp.factorial(t)
    return sp.expand(sum((u + w) * bn(lo, t[0]) * bn(hi - lo, t[1]) * bn(K - hi, t[2])
                          for t, (u, w) in _sign_table(D, less).items())), c, K, x, y


def check_symbolic():
    table6 = _sign_table(6)
    nz = {t: u + w for t, (u, w) in table6.items() if u + w}
    assert nz == {(0, 1, 3): -20, (0, 3, 1): -4, (1, 0, 3): 4, (1, 1, 2): 16,
                  (1, 2, 1): 4, (2, 1, 1): -4, (3, 0, 1): 4}, nz
    P, c, K, x, y = _slope_poly(6)
    expect = (sp.Rational(2, 3) * (K - y)
              * (6 * K**2 * x - 5 * K**2 * y - 12 * K * x**2 + 18 * K * x
                 + 10 * K * y**2 - 15 * K * y + 8 * x**3 - 12 * x**2 + 16 * x
                 - 6 * y**3 + 12 * y**2 - 12 * y))
    assert sp.expand(P - expect) == 0
    sub = sp.factor(P.subs({x: c, y: 2 * c}))
    expect2 = sp.Rational(8, 3) * c * (-K + 2 * c) * (-K + 2 * c - 1) * (-K + 5 * c - 2)
    assert sp.expand(sub - expect2) == 0
    Q, _, _, _, _ = _slope_poly(6, less=False)
    comp = sp.expand(Q - P.subs({x: K - x, y: K - y}, simultaneous=True))
    assert comp == 0
    P8, _, _, _, _ = _slope_poly(8)
    d8 = sp.factor(P8.subs({x: c, y: 2 * c, K: 5 * c - 2}))
    expect8 = sp.Rational(64, 5) * c**2 * (c - 1) * (2 * c - 1) * (3 * c - 2) * (3 * c - 1)
    assert sp.expand(d8 - expect8) == 0
    table8 = {t: u + w for t, (u, w) in _sign_table(8).items() if u + w}
    print('slope table (D=6):', nz)
    print('slope table (D=8, nonzero entries):', table8)
    print('symbolic slope identities: ok')


def check_rho8_bound():
    c = sp.symbols('c')
    expr = 116 * 64 * c**2 * (c - 1) * (2 * c - 1) * (3 * c - 2) * (3 * c - 1) \
        - 5 * sp.prod(5 * c - 2 + i for i in range(6))
    p = sp.Poly(sp.expand(expr.subs(c, c + 6)), c)
    coeffs = p.all_coeffs()
    assert all(v >= 0 for v in coeffs), coeffs
    # exact value at the left end, c = 6: 1/rho8 = 115.68...
    c6 = Fraction(5 * math.prod(28 + i for i in range(6)),
                  64 * 36 * 5 * 11 * 16 * 17)
    assert 115 < c6 < 116
    print('1/rho8 <= 116 for all c >= 6: polynomial coefficients after',
          'c = 6 + t are nonnegative; 1/rho8 = %.4f at c = 6' % c6)


def check_not_identically_zero():
    """Mask 1...101 with (P, R) != (0, 0): every root has
    m <= 3K(K+1) + 1, and none of these m is admissible for 20 <= k <= 39."""
    for k in range(20, 40):
        assert len(admissible(k, 3 * (k + 1) * (k + 2) + 1)) == 0, k
    print('mask 1...101, 20 <= k <= 39: no admissible m <= 3(k+1)(k+2)+1')


def check_character_formula():
    """coef/total vs full enumeration for small cases."""
    bad = 0
    for k, n in ((4, 6), (4, 7), (5, 6), (5, 7), (4, 8)):
        tab = {}
        for s in itertools.permutations(range(n)):
            l2 = s[n - 1] < s[n - 2]
            l6 = sum(s[b] < s[n - 6] for b in range(n - 5, n))
            sg = (-1) ** (l2 + l6)
            for e in range(k - 3, n - 2):
                for st in range(e + 1, n - 1):
                    w = [s[j] for j in range(e - k + 3, e + 1)] + [s[st], s[st + 1]]
                    o = sorted(w)
                    t = tuple(o.index(x) + 1 for x in w)
                    tab[t] = tab.get(t, 0) + sg
        for v in itertools.permutations(range(1, k + 1)):
            if total(k, v, n) != Fraction(tab.get(v, 0) * math.factorial(k), math.factorial(n)):
                bad += 1
    print('character coefficient check: %d mismatches' % bad)
    assert bad == 0


def _check_one_k_small(k):
    """Full pattern check for k = 7, 11, 15. Returns (stats, bad_patterns)."""
    from functools import lru_cache as _lc

    raw = globals()['coef']

    @_lc(None)
    def cc(kk, items, D):
        return raw(kk, dict(items), D)

    orig = raw
    globals()['coef'] = lambda kk, T, D=6: cc(kk, tuple(sorted(T.items())), D)
    try:
        K = k + 1
        cnt = 0
        roots = Counter()
        admissible_roots = Counter()
        fail = []
        famlist = fam(k)
        nzmin = min(abs(rho(k, c, d)) for _, c, d in famlist if rho(k, c, d))
        M = int(3 + 7 / nzmin)
        adm = set(map(int, admissible(k, max(M, 2000))))
        for v2, c, d in famlist:
            r = rho(k, c, d)
            eps = (-1) ** ((c < v2) + (d < v2))
            val = K - v2 - abs(v2 - d) if c < d else v2 - abs(v2 - d)
            rest = [x for x in range(1, k + 1) if x not in (v2, c, d)]
            for a, b, v1 in itertools.permutations(rest, 3):
                de = (-1) ** ((d < c) + (v2 < v1) + (c < v1) + (d < v1))
                if de * K + 2 * eps * val != 0:
                    continue
                cnt += 1
                v = (a, b, v1, v2, c, d)
                S = {m: total(k, v, k + m) for m in (1, 2, 3)}
                zs = [m for m in (1, 2, 3) if S[m] == 0]
                if r:
                    xx = 3 - S[3] / r
                    if xx.denominator == 1 and xx > 3:
                        zs.append(int(xx))
                elif S[3] == 0:
                    fail.append((v, 'constant zero'))
                for m in zs:
                    roots[m] += 1
                    if m in adm:
                        admissible_roots[m] += 1
                        fail.append((v, m))
        return {'k': k, 'tuples': cnt, 'roots': dict(sorted(roots.items())),
                'admissible_roots': dict(sorted(admissible_roots.items())),
                'fail': fail}, fail
    finally:
        globals()['coef'] = orig


def check_k7_n9():
    """Full enumeration over S_9 for the four leftover k=7 patterns."""
    n = 9
    k = 7
    S = np.array(list(itertools.permutations(range(n))), dtype=np.int8)
    L = [(S[:, i + 1:] < S[:, i:i + 1]).sum(1) for i in range(n)]
    sg = {'26': 1 - 2 * ((L[7] + L[3]) % 2), '46': 1 - 2 * ((L[5] + L[3]) % 2)}
    tails = [(6, 3, 5, 1, 2, 4), (7, 3, 5, 1, 2, 4),
             (1, 5, 3, 7, 6, 4), (2, 5, 3, 7, 6, 4)]
    out = []
    for t in tails:
        v = tuple(x for x in range(1, 8) if x not in t) + t
        occ = np.zeros(len(S), int)
        for e in range(4, 7):
            for st in range(e + 1, 8):
                J = list(range(e - 4, e + 1)) + [st, st + 1]
                W = S[:, J]
                ok = np.ones(len(S), bool)
                o = np.argsort(v)
                for a, b in zip(o, o[1:]):
                    ok &= W[:, a] < W[:, b]
                occ += ok
        sums = {q: int((occ * s).sum()) for q, s in sg.items()}
        out.append((v, sums))
        print('k=7 n=9', v, sums)
        assert sums['26'] == 0 and sums['46'] == 100
    return out


def run_large_k(k):
    f = fam(k)
    rs = [abs(rho(k, c, d)) for _, c, d in f]
    nz = [r for r in rs if r]
    M = int(3 + 7 / min(nz))
    adm = [int(x) for x in admissible(k, M)]
    res = [m for m in adm if m <= 2 or any(r * (m - 3) <= 7 for r in set(nz))]
    zero = [(v2, c, d) for (v2, c, d), r in zip(f, rs) if not r]
    return {'k': k, 'fam': len(f), 'M': M, 'adm': len(adm),
            'residual': res, 'zero_slope': zero}


def main():
    t0 = time.time()
    check_symbolic()
    check_rho8_bound()
    check_not_identically_zero()
    check_character_formula()

    # k >= 19, k = 3 mod 4 up to 55: no admissible residual m.
    for k in range(19, 56, 4):
        st = run_large_k(k)
        print(st, flush=True)
        assert st['residual'] == []

    # k = 7, 11, 15: pattern by pattern.
    results = {}
    with ProcessPoolExecutor(max_workers=3, initializer=_worker_init,
                             initargs=(os.getpid(),)) as ex:
        for k, (st, fail) in ex.map(_check_one_k_small_wrap, (7, 11, 15)):
            results[k] = st
            print(st['k'], 'tuples', st['tuples'], 'roots', st['roots'],
                  'admissible roots', st['admissible_roots'],
                  'fail', len(fail), flush=True)
    assert results[7]['admissible_roots'] == {2: 4}
    assert results[11]['admissible_roots'] == {}
    assert results[15]['admissible_roots'] == {}
    assert results[7]['tuples'] == 144
    assert results[11]['tuples'] == 3696
    assert results[15]['tuples'] == 21120

    check_k7_n9()
    print('total %.1fs' % (time.time() - t0))
    print('identically zero family: all checks pass')


def _check_one_k_small_wrap(k):
    st, fail = _check_one_k_small(k)
    return k, (st, fail)


if __name__ == '__main__':
    main()
