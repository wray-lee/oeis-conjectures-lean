"""Integer roots of the weighted pattern count for 4 <= k <= 19.

For a vincular pattern of length k with adjacency mask, let S(m) be k!
times the average, over all permutations in S_n, of the
character (-1)^(L_{n-2}+L_{n-4}) weighted pattern count, where n = k+m.
Homomesy would force S(m) = 0 for every m >= 0. For m >= 1, S(m) is,
after removing a common positive factor, an integer quadratic in m whose
coefficients come from insertion counting over the merged sequence of the
k matched values and the free tail values. This script enumerates every
integer root m >= 1 for 4 <= k <= 19, grouped by mask type and last four
pattern values, then keeps the roots that pass the integrality condition
k! | lcm(1..n) * C(m+B, B), B the number of blocks of the mask. The
patterns whose S is identically zero are listed separately.

Usage: python roots.py [k0 k1]
"""
import itertools
import math
import os
import random
import sys
import threading
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

import numpy as np

try:
    import psutil

    psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
except Exception:
    psutil = None


def _sign(parity):
    return -1 if parity & 1 else 1


# Closed forms for L * (k! c_T), L = K(K+1), K = k+1, by tail class T.
# Derived by inserting free tail values into the k matched values in rank
# order. Checked below against direct merged sequence enumeration.
def a_scaled(k, v1, v2, v3, v4):
    K = k + 1
    L = K * (K + 1)
    delta = _sign((v4 < v3) + (v2 < v1) + (v3 < v1) + (v4 < v1))
    s10 = _sign((v4 < v3) + (v3 < v2) + (v4 < v2))
    a10 = s10 * (K - 2 * v2) * (K + 1)
    srt = sorted((v2, v3, v4))
    s01 = _sign(v4 < v3)
    a01 = s01 * (2 * srt[0] - 2 * srt[1] + 2 * srt[2] - K) * (K + 1)
    su3 = _sign((v3 < v2) + (v4 < v2))
    au3 = su3 * (K - 2 * abs(v2 - v4)) * (K + 1)
    d = abs(v3 - v4)
    a00 = s01 * (-2 * d) * (K - v3 - v4)
    lo, hi = min(v3, v4), max(v3, v4)
    tot = 0
    for g in range(k + 1):
        eta = -1 if lo <= g < hi else 1
        inner = (k + 2 - 2 * (v4 - g)) if g < v4 else (k - 2 * (g - v4))
        tot += eta * inner
    return (delta * L, a10, a01, a00, au3, tot)


def a_fracs(k, v1, v2, v3, v4):
    K = k + 1
    L = K * (K + 1)
    return tuple(Fraction(a, L) for a in a_scaled(k, v1, v2, v3, v4))


def generic_a(k, T, matched_values):
    """k! c_T by brute merged sequence enumeration."""
    f = 4 - len(T)
    r = k + f
    free_offs = [o for o in range(4) if o not in T]
    val_of_off = dict(zip(T, matched_values))
    total = 0
    cnt = 0
    for assign in itertools.permutations(range(r), f) if f else [()]:
        used = set(assign)
        slot_of_val = [0] * (k + 1)
        it = iter(s for s in range(r) if s not in used)
        for v in range(1, k + 1):
            slot_of_val[v] = next(it)
        s = {}
        for o in range(4):
            if o in val_of_off:
                s[o] = slot_of_val[val_of_off[o]]
        for o, sl in zip(free_offs, assign):
            s[o] = sl
        total += _sign((s[3] < s[2]) + (s[1] < s[0]) + (s[2] < s[0]) + (s[3] < s[0]))
        cnt += 1
    return Fraction(total, cnt)


def binom_int(n, r):
    if r < 0 or n < r or n < 0:
        return 0
    return math.comb(n, r)


def mask_params(k, bits):
    """bits[0..k-2]; return (w,x,y,b,bp) for the last three adjacencies
    and the block counts of the first k-2 and first k-3 pattern positions."""
    w, x, y = bits[k - 4], bits[k - 3], bits[k - 2]
    b = 1 + sum(1 for i in range(k - 3) if bits[i] == 0)
    bp = 1 + sum(1 for i in range(k - 4) if bits[i] == 0)
    return w, x, y, b, bp


def class_counts(k, w, x, y, b, bp, m):
    """Placement counts by surviving tail class, for m >= 0."""
    C = {'1111': 0, '023': 0, '123': 0, '23': 0, '012': 0, '12': 0}
    if m == 0:
        C['1111'] = 1
        return C
    if x == 1 and w == 1:
        C['1111'] = binom_int(m + b - 1, b - 1)
        C['012'] = binom_int(m + b - 2, b - 1) if y else 0
    elif x == 1 and w == 0:
        C['1111'] = binom_int(m + bp - 1, bp - 1)
        C['123'] = binom_int(m + bp - 1, bp)
        C['012'] = C['123'] if y else 0
    elif x == 0 and w == 1 and b == 1:
        C['1111'] = 1
        C['023'] = 1
        C['23'] = m - 1
        C['012'] = 1 if y else 0
        C['12'] = (m - 1) if y else 0
    elif x == 0 and w == 1:
        C['1111'] = binom_int(m + b - 1, b - 1)
        C['023'] = binom_int(m + b - 2, b - 1)
        C['23'] = binom_int(m + b - 2, b)
        C['012'] = C['023'] if y else 0
        C['12'] = C['23'] if y else 0
    else:
        C['1111'] = binom_int(m + b - 2, b - 2)
        C['023'] = binom_int(m + b - 2, b - 1)
        C['123'] = C['023']
        C['23'] = binom_int(m + b - 2, b)
        C['012'] = C['023'] if y else 0
        C['12'] = C['23'] if y else 0
    return C


CLS_KEYS = ['1111', '023', '123', '23', '012', '12']


def s_value(k, last4, bits, m):
    """S(m) = k! * sum over placements of c_J, exact Fraction."""
    w, x, y, b, bp = mask_params(k, bits)
    A = a_fracs(k, *last4)
    C = class_counts(k, w, x, y, b, bp, m)
    return sum(A[i] * C[CLS_KEYS[i]] for i in range(6))


def quad_coeffs(k, last4, w, x, y, b, bp):
    """Integer quadratic (q2,q1,q0) in m, scaled by L, whose positive
    roots for m >= 1 are exactly the roots of S(m)."""
    a11, a10, a01, a00, au3, au2 = a_scaled(k, *last4)
    if x == 1 and w == 1:
        return (0, a11 + (au3 if y else 0), a11 * (b - 1))
    if x == 1 and w == 0:
        return (0, a01 + (au3 if y else 0), bp * a11)
    if x == 0 and w == 1 and b == 1:
        P = a11 + a10 + (au3 if y else 0)
        R = a00 + (au2 if y else 0)
        return (0, R, P - R)
    Z = a00 + (au2 if y else 0)
    if x == 0 and w == 1:
        X = a10 + (au3 if y else 0)
        return (Z, b * a11 + b * X - Z, b * a11 * (b - 1))
    X = a10 + a01 + (au3 if y else 0)
    return (Z, b * X - Z, b * (b - 1) * a11)


PRIMES = [p for p in range(2, 40) if all(p % q for q in range(2, p))]


def vp_fact(n, p):
    e = 0
    while n:
        n //= p
        e += n
    return e


def vp_lcm(n, p):
    e = 0
    q = p
    while q <= n:
        e += 1
        if q > n // p:
            break
        q *= p
    return e


def vp_binom(N, j, p):
    return vp_fact(N, p) - vp_fact(j, p) - vp_fact(N - j, p)


def integrality_ok(k, m, B):
    n = k + m
    for p in PRIMES:
        if p > k:
            break
        if vp_fact(k, p) > vp_lcm(n, p) + vp_binom(m + B, B, p):
            return False
    return True


def keys_for_k(k):
    """Mask type keys (case, y, b, bp, B, multiplicity)."""
    out = []
    if k == 4:
        for w, x, y in itertools.product((0, 1), repeat=3):
            b = 1 + (w == 0)
            B = b + (x == 0) + (y == 0)
            case = '11' if x and w else '10' if x else '01b1' if b == 1 else '01' if w else '00'
            out.append((case, y, b, 1, B, 1))
        return out
    for y in (0, 1):
        for bp in range(1, k - 2):
            mult = math.comb(k - 4, bp - 1)
            out.append(('11', y, bp, bp, bp + (y == 0), mult))
            out.append(('10', y, bp + 1, bp, bp + 1 + (y == 0), mult))
            if bp == 1:
                out.append(('01b1', y, 1, 1, 2 + (y == 0), 1))
            else:
                out.append(('01', y, bp, bp, bp + 1 + (y == 0), mult))
            out.append(('00', y, bp + 1, bp, bp + 2 + (y == 0), mult))
    return out


def rep_bits(k, key):
    case, y, b, bp, B, mult = key
    x = 1 if case in ('11', '10') else 0
    w = 1 if case in ('11', '01b1', '01') else 0
    if k == 4:
        return (w, x, y)
    bits = [0] * (k - 1)
    for i in range(bp - 1):
        bits[i] = 0
    for i in range(bp - 1, k - 4):
        bits[i] = 1
    bits[k - 4] = w
    bits[k - 3] = x
    bits[k - 2] = y
    return tuple(bits)


def quad_arrays(case, y, b, bp, A):
    a11, a10, a01, a00, au3, au2 = A
    yu3 = au3 if y else 0
    if case == '11':
        return 0 * a11, a11 + yu3, a11 * (b - 1)
    if case == '10':
        return 0 * a11, a01 + yu3, bp * a11
    if case == '01b1':
        P = a11 + a10 + yu3
        R = a00 + (au2 if y else 0)
        return 0 * a11, R, P - R
    Z = a00 + (au2 if y else 0)
    if case == '01':
        X = a10 + yu3
        return Z, b * a11 + b * X - Z, b * a11 * (b - 1)
    X = a10 + a01 + yu3
    return Z, b * X - Z, b * (b - 1) * a11


def triple_data(k):
    """Rows over (v2,v3,v4) triples and v1 intervals with constant sign."""
    K = k + 1
    rows = []
    for v2, v3, v4 in itertools.permutations(range(1, k + 1), 3):
        s10 = -1 if (v4 < v3) + (v3 < v2) + (v4 < v2) & 1 else 1
        a10 = s10 * (K - 2 * v2) * (K + 1)
        s0, s1, s2 = sorted((v2, v3, v4))
        s01 = -1 if v4 < v3 else 1
        a01 = s01 * (2 * s0 - 2 * s1 + 2 * s2 - K) * (K + 1)
        d = abs(v3 - v4)
        a00 = s01 * (-2 * d) * (K - v3 - v4)
        su3 = -1 if (v3 < v2) + (v4 < v2) & 1 else 1
        au3 = su3 * (K - 2 * abs(v2 - v4)) * (K + 1)
        lo, hi = min(v3, v4), max(v3, v4)
        tot = 0
        for g in range(k + 1):
            eta = -1 if lo <= g < hi else 1
            inner = (k + 2 - 2 * (v4 - g)) if g < v4 else (k - 2 * (g - v4))
            tot += eta * inner
        base = (v4 < v3)
        bounds = [(1, s0 - 1), (s0 + 1, s1 - 1), (s1 + 1, s2 - 1), (s2 + 1, k)]
        below = [0, 1, 2, 3]
        for (v1lo, v1hi), nb in zip(bounds, below):
            if v1hi < v1lo:
                continue
            delta = -1 if (base + nb) & 1 else 1
            rows.append((v2, v3, v4, v1lo, v1hi, delta * K * (K + 1),
                         a10, a01, a00, au3, tot))
    return np.array(rows, dtype=np.int64)


def find_roots_one_k(k):
    """Returns (stats, survivor points). Survivor points are
    (last4, key, m) triples that are roots and pass integrality."""
    arr = triple_data(k)
    v2a, v3a, v4a = arr[:, 0], arr[:, 1], arr[:, 2]
    v1lo, v1hi = arr[:, 3], arr[:, 4]
    wgt = (v1hi - v1lo + 1).astype(np.int64)
    A = [arr[:, i] for i in range(5, 11)]
    res = {'k': k, 'roots': 0, 'roots_mw': 0, 'survivors': 0,
           'survivors_mw': 0, 'maxroot': 0, 'ident0_last4': 0}
    surv = []
    for key in keys_for_k(k):
        case, y, b, bp, B, mult = key
        q2, q1, q0 = quad_arrays(case, y, b, bp, A)
        ident = (q2 == 0) & (q1 == 0) & (q0 == 0)
        if ident.any():
            res['ident0_last4'] += int(wgt[ident].sum())
        cand = []
        lin = (q2 == 0) & (q1 != 0)
        if lin.any():
            idx = np.nonzero(lin)[0]
            qq1, qq0 = q1[idx], q0[idx]
            ok = (qq0 != 0) & (qq0 % qq1 == 0) & ((qq0 < 0) != (qq1 < 0))
            for j in idx[ok]:
                cand.append((int(j), int(-q0[j] // q1[j])))
        qua = q2 != 0
        if qua.any():
            idx = np.nonzero(qua)[0]
            D = q1[idx].astype(np.int64) ** 2 - 4 * q2[idx].astype(np.int64) * q0[idx].astype(np.int64)
            Dm = D >= 0
            idx, D = idx[Dm], D[Dm]
            if len(idx):
                s = np.floor(np.sqrt(np.maximum(D, 0).astype(np.float64))).astype(np.int64)
                for _ in range(3):
                    inc = (s + 1) * (s + 1) <= D
                    if not inc.any():
                        break
                    s = np.where(inc, s + 1, s)
                for _ in range(3):
                    dec = s * s > D
                    if not dec.any():
                        break
                    s = np.where(dec, s - 1, s)
                sq = s * s == D
                for jj in idx[sq]:
                    cand.append((int(jj), None))
        bits = rep_bits(k, key)
        for j, m in cand:
            if m is None:
                q2j, q1j, q0j = int(q2[j]), int(q1[j]), int(q0[j])
                Dj = q1j * q1j - 4 * q2j * q0j
                sj = math.isqrt(Dj)
                if sj * sj != Dj:
                    continue
                ms = set()
                for num in (-q1j - sj, -q1j + sj):
                    if num % (2 * q2j) == 0:
                        mm = num // (2 * q2j)
                        if mm >= 1:
                            ms.add(mm)
                roots_j = ms
            else:
                roots_j = {m}
            for mm in roots_j:
                wj = int(wgt[j])
                for v1 in range(int(v1lo[j]), int(v1hi[j]) + 1):
                    l4 = (v1, int(v2a[j]), int(v3a[j]), int(v4a[j]))
                    if s_value(k, l4, bits, mm) != 0:
                        raise AssertionError('spurious root %s %s %s' % (k, l4, mm))
                res['roots'] += wj
                res['roots_mw'] += wj * mult
                res['maxroot'] = max(res['maxroot'], mm)
                if integrality_ok(k, mm, B):
                    res['survivors'] += wj
                    res['survivors_mw'] += wj * mult
                    for v1 in range(int(v1lo[j]), int(v1hi[j]) + 1):
                        surv.append(((v1, int(v2a[j]), int(v3a[j]), int(v4a[j])), key, mm))
    return res, surv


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


def self_check_closed_forms():
    """Closed forms vs merged sequence enumeration, and quadratic roots
    vs direct class counts."""
    bad = 0
    tot = 0
    for k in (4, 5, 6, 7):
        quad = list(itertools.permutations(range(1, k + 1), 4))
        if k >= 6:
            random.seed(7)
            quad = random.sample(quad, 300)
        for last4 in quad:
            a = a_fracs(k, *last4)
            expect = [generic_a(k, (0, 1, 2, 3), last4),
                      generic_a(k, (0, 2, 3), (last4[1], last4[2], last4[3])),
                      generic_a(k, (1, 2, 3), (last4[1], last4[2], last4[3])),
                      generic_a(k, (2, 3), (last4[2], last4[3])),
                      generic_a(k, (0, 1, 2), (last4[1], last4[2], last4[3])),
                      generic_a(k, (1, 2), (last4[2], last4[3]))]
            tot += 1
            if tuple(expect) != a:
                bad += 1
                if bad <= 3:
                    print('MISMATCH k', k, last4, a, expect)
    print('closed-form check: %d cases, %d mismatches' % (tot, bad), flush=True)
    assert bad == 0

    bad = 0
    tot = 0
    random.seed(11)
    for k in range(4, 10):
        pats = list(itertools.permutations(range(1, k + 1), 4))
        if k >= 8:
            pats = random.sample(pats, 400)
        masks = list(itertools.product((0, 1), repeat=3))
        heads = list(itertools.product((0, 1), repeat=max(0, k - 4)))
        for last4 in pats:
            for tail in masks:
                for head in (heads if k <= 6 else [random.choice(heads) for _ in range(3)]):
                    bits = tuple(head) + tail
                    w, x, y, b, bp = mask_params(k, bits)
                    q2, q1, q0 = quad_coeffs(k, last4, w, x, y, b, bp)
                    for m in (1, 2, 3, 5, 8, 13):
                        s = s_value(k, last4, bits, m)
                        q = q2 * m * m + q1 * m + q0
                        tot += 1
                        if (s == 0) != (q == 0):
                            bad += 1
                            if bad <= 5:
                                print('QUAD MISMATCH', k, last4, bits, m, s, q)
    print('quadratic-root check: %d checks, %d mismatches' % (tot, bad), flush=True)
    assert bad == 0


def main():
    k0 = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    k1 = int(sys.argv[2]) if len(sys.argv) > 2 else 19
    if not (4 <= k0 <= k1 <= 19):
        sys.exit('expected 4 <= k0 <= k1 <= 19')
    t0 = time.time()
    self_check_closed_forms()
    ks = list(range(k0, k1 + 1))
    results = {}
    unknown = False
    with ProcessPoolExecutor(max_workers=min(8, len(ks)),
                             initializer=_worker_init,
                             initargs=(os.getpid(),)) as ex:
        for k, (res, surv) in ex.map(_run_one, ks):
            results[k] = res
            print(k, res, flush=True)
    print('total %.1fs' % (time.time() - t0))
    expected_survivors_mw = {4: 14, 5: 124, 6: 924, 7: 2416, 8: 3234, 9: 3320,
                             10: 7572, 11: 78954, 12: 856, 13: 32016,
                             14: 15288, 15: 9900, 16: 0, 17: 1020,
                             18: 0, 19: 0}
    if k0 == 4 and k1 == 19:
        for k in ks:
            assert results[k]['survivors_mw'] == expected_survivors_mw[k], \
                (k, results[k]['survivors_mw'], expected_survivors_mw[k])
        print('all survivor counts match the expected table')


def _run_one(k):
    res, surv = find_roots_one_k(k)
    return k, (res, surv)


if __name__ == '__main__':
    main()
