"""Excluding the surviving points for k <= 17 with two more characters.

The previous script (roots.py) leaves, for each k <= 17, a finite list of
points (last four pattern values, mask type, m) where S(m) = 0 and the
integrality condition holds. For every such point, expanded to last six
pattern values and concrete masks, at least one of the two character sums
    W26 = sum_sigma occ * (-1)^(L_{n-2}+L_{n-6}) / (n!/k!)
    W46 = sum_sigma occ * (-1)^(L_{n-4}+L_{n-6}) / (n!/k!)
is nonzero. Homomesy would force both sums to zero (the characters are
constant on the orbit and sum to zero over all permutations), so no
surviving point is homomesic.

Method: W = sum over the 64 tail occupancy classes T (offsets 0..5 are
positions n-6..n-1) of N_T * S_T, where N_T(mask, m) counts placements by
occupied tail set (position DP; the adjacency constraint depends on how
many pattern positions have been taken, so concrete masks are used, not
multiplicities) and S_T(last6) is the sign sum over merged sequences of
the k matched values interleaved with free tail values (subset DP over
matched positions, exact integers). Counts are computed modulo the prime
1004535809; nonzero mod p implies nonzero exactly, and any double zero
mod p would be recomputed exactly. All double zero counts below are zero.
k = 4, 5 go through assignment grouping (exact). Runs before the counting
a self-check of W against full permutation enumeration for n = 6.

Usage: python survivor_exclusion.py [k ...]
"""
import itertools
import math
import os
import random
import sys
import threading
import time
from array import array
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

import numpy as np

try:
    import psutil

    psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
except Exception:
    psutil = None

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import roots as ROOTS

PMOD = 1004535809

PF26 = [0] * 6
for i in range(1, 6):
    PF26[i] |= 1
PF26[5] |= 1 << 4
PF46 = [0] * 6
for i in range(1, 6):
    PF46[i] |= 1
for i in (3, 4, 5):
    PF46[i] |= 1 << 2
PARITY = np.array([bin(v).count('1') & 1 for v in range(64)], dtype=np.int64)


def _pop_parity(x):
    return bin(x).count('1') & 1


def dp_counts_exact(k, bits, m):
    """Exact placement counts by tail occupancy class, left to right."""
    n = k + m
    dp = {(0, 0, 0): 1}
    for i in range(n):
        off = i - (n - 6)
        nd = {}
        for (c, prev, T), v in dp.items():
            if not (c > 0 and c < k and prev and bits[c - 1]):
                key = (c, 0, T)
                nd[key] = nd.get(key, 0) + v
            if c < k and (c == 0 or prev or not bits[c - 1]):
                nT = T | (1 << off) if 0 <= off <= 5 else T
                key = (c + 1, 1, nT)
                nd[key] = nd.get(key, 0) + v
        dp = nd
    out = [0] * 64
    for (c, prev, T), v in dp.items():
        if c == k:
            out[T] += v
    return out


def dp_all_m_mod(k, bits, mmax, p=PMOD):
    """Counts modulo p for all m <= mmax, right to left, per mask."""
    Lmax = k + mmax
    dp = np.zeros((k + 1, 2, 64), dtype=np.int64)
    dp[0, 0, 0] = 1
    j_of = [k - 1 - c for c in range(k + 1)]
    skip_ok = np.zeros((k + 1, 2), dtype=bool)
    take_ok = np.zeros((k + 1, 2), dtype=bool)
    for c in range(k + 1):
        for nt in (0, 1):
            if c == k:
                skip_ok[c, nt] = True
                continue
            bit = bits[j_of[c]] if c > 0 else 0
            skip_ok[c, nt] = not (c > 0 and nt and bit)
            take_ok[c, nt] = (c == 0) or (nt == 1) or (not bit)
    out = {}
    for d in range(Lmax):
        nd = np.zeros_like(dp)
        nd[:, 0, :] = (dp * skip_ok[:, :, None]).sum(axis=1) % p
        src = (dp * take_ok[:, :, None]).sum(axis=1) % p
        src[k] = 0
        tbit = 0
        if d < 6:
            tbit = 1 << (5 - d)
        if tbit:
            shifted = src.copy()
            for b in range(64):
                if not (b & tbit):
                    shifted[:, b | tbit] = src[:, b]
                    shifted[:, b] = 0
            src = shifted
        nd[1:, 1, :] += src[:-1]
        dp = nd % p
        L = d + 1
        if L >= k:
            out[L - k] = dp[k].sum(axis=0) % p
    return out


def sign_sums_single(k, last_vals):
    """Exact sign sums (S26, S46) for one last-six assignment."""
    T = 0
    for o in last_vals:
        T |= 1 << o
    free = [o for o in range(6) if not (T >> o) & 1]
    f = len(free)
    off_at_pos = [None] * k
    for o, v in last_vals.items():
        off_at_pos[v - 1] = o
    free_mask = 0
    for o in free:
        free_mask |= 1 << o
    sub_to_mask = []
    for s in range(1 << f):
        mm = 0
        for jj in range(f):
            if (s >> jj) & 1:
                mm |= 1 << free[jj]
        sub_to_mask.append(mm)

    def mu_mask(pos):
        mm = 0
        for o, v in last_vals.items():
            if v - 1 >= pos:
                mm |= 1 << o
        return mm

    dp = [[None] * (1 << f) for _ in range(k + 1)]
    for s in range(1 << f):
        dp[0][s] = [0, 0]
    dp[0][0] = [1, 1]
    order = sorted(range(1 << f), key=lambda s: bin(s).count('1'))
    for pos in range(k + 1):
        mu = mu_mask(pos)
        for s in order:
            cur = dp[pos][s]
            if cur is None or cur == [0, 0]:
                if cur is None:
                    continue
            U = mu | (free_mask & ~sub_to_mask[s])
            for jj in range(f):
                if (s >> jj) & 1:
                    continue
                o = free[jj]
                ns = s | (1 << jj)
                t = dp[pos][ns]
                if t is None:
                    t = [0, 0]
                f26 = -1 if _pop_parity(PF26[o] & U) else 1
                f46 = -1 if _pop_parity(PF46[o] & U) else 1
                t[0] += cur[0] * f26
                t[1] += cur[1] * f46
                dp[pos][ns] = t
        if pos == k:
            break
        o_mat = off_at_pos[pos]
        for s in range(1 << f):
            cur = dp[pos][s]
            if cur is None:
                continue
            U = mu | (free_mask & ~sub_to_mask[s])
            if o_mat is None:
                f26 = f46 = 1
            else:
                f26 = -1 if _pop_parity(PF26[o_mat] & U) else 1
                f46 = -1 if _pop_parity(PF46[o_mat] & U) else 1
            t = dp[pos + 1][s]
            if t is None:
                t = [0, 0]
            t[0] += cur[0] * f26
            t[1] += cur[1] * f46
            dp[pos + 1][s] = t
    full = dp[k][(1 << f) - 1]
    return full[0], full[1]


def sign_sums_batch(k, offsets, vals):
    """Batch version of sign_sums_single over numpy rows."""
    B = vals.shape[0]
    offs = list(offsets)
    free = [o for o in range(6) if o not in offs]
    f = len(free)
    nsub = 1 << f
    PF26a = np.array(PF26 + [0], dtype=np.int64)
    PF46a = np.array(PF46 + [0], dtype=np.int64)
    MU = np.zeros((B, k + 1), dtype=np.int64)
    off_at = np.full((B, k), 6, dtype=np.int64)
    for ci, o in enumerate(offs):
        rank = vals[:, ci] - 1
        MU |= ((rank[:, None] >= np.arange(k + 1)[None, :]) * (1 << o)).astype(np.int64)
        off_at[np.arange(B), np.clip(rank, 0, k - 1)] = o
    submask = np.zeros(nsub, dtype=np.int64)
    for s in range(nsub):
        mm = 0
        for jj in range(f):
            if (s >> jj) & 1:
                mm |= 1 << free[jj]
        submask[s] = mm
    free_mask = 0
    for o in free:
        free_mask |= 1 << o
    free_un = (free_mask & ~submask)
    order = sorted(range(nsub), key=lambda s: bin(s).count('1'))
    dp26 = np.zeros((k + 1, B, nsub), dtype=np.int64)
    dp46 = np.zeros((k + 1, B, nsub), dtype=np.int64)
    dp26[0, :, 0] = 1
    dp46[0, :, 0] = 1
    for pos in range(k + 1):
        U = MU[:, pos][:, None] | free_un[None, :]
        for jj in range(f):
            o = free[jj]
            src_idx = np.array([s for s in range(nsub) if not (s >> jj) & 1])
            dst_idx = src_idx | (1 << jj)
            s26 = 1 - 2 * PARITY[(PF26a[o] & U)[:, src_idx]]
            s46 = 1 - 2 * PARITY[(PF46a[o] & U)[:, src_idx]]
            for pc in range(f):
                grp = [int(s) for s in src_idx if bin(int(s)).count('1') == pc]
                if not grp:
                    continue
                gi = np.array(grp)
                di = gi | (1 << jj)
                pos_in_src = {int(s): i for i, s in enumerate(src_idx)}
                cols = np.array([pos_in_src[g] for g in grp])
                dp26[pos][:, di] += dp26[pos][:, gi] * s26[:, cols]
                dp46[pos][:, di] += dp46[pos][:, gi] * s46[:, cols]
        if pos == k:
            break
        o_mat = off_at[:, pos]
        s26 = 1 - 2 * PARITY[PF26a[o_mat][:, None] & U]
        s46 = 1 - 2 * PARITY[PF46a[o_mat][:, None] & U]
        dp26[pos + 1] += dp26[pos] * s26
        dp46[pos + 1] += dp46[pos] * s46
    return dp26[k, :, nsub - 1].copy(), dp46[k, :, nsub - 1].copy()


def count_assignment(k, bits, m, assign):
    """Placements with pattern index i fixed at tail offset assign[i]."""
    n = k + m
    forced = {}
    for i, o in enumerate(assign):
        if o >= 0:
            forced[n - 6 + o] = i
    dp = {(0, 0): 1}
    for pos in range(n):
        nd = {}
        for (c, prev), v in dp.items():
            if pos not in forced:
                if not (c > 0 and c < k and prev and bits[c - 1]):
                    nd[(c, 0)] = nd.get((c, 0), 0) + v
            if c < k and (c == 0 or prev or not bits[c - 1]):
                if pos in forced and forced[pos] != c:
                    pass
                elif pos >= n - 6 and assign[c] != pos - (n - 6):
                    pass
                elif pos < n - 6 and assign[c] >= 0:
                    pass
                else:
                    nd[(c + 1, 1)] = nd.get((c + 1, 1), 0) + v
        dp = nd
        if not dp:
            break
    return sum(v for (c, prev), v in dp.items() if c == k)


def assignments(k):
    res = []

    def rec(i, used, cur):
        if i == k:
            res.append(tuple(cur))
            return
        cur.append(-1)
        rec(i + 1, used, cur)
        cur.pop()
        for o in range(6):
            if o not in used:
                cur.append(o)
                used.add(o)
                rec(i + 1, used, cur)
                used.discard(o)
                cur.pop()

    rec(0, set(), [])
    return res


def W_small(k, pat, bits, m, which):
    tot = 0
    for assign in assignments(k):
        cnt = count_assignment(k, bits, m, assign)
        if not cnt:
            continue
        lv = {}
        for i, o in enumerate(assign):
            if o >= 0:
                lv[o] = pat[i]
        s2, s6 = sign_sums_single(k, lv)
        tot += cnt * (s2 if which == '26' else s6)
    return tot


def W_exact(k, pat, bits, m, which):
    if k >= 6:
        N = dp_counts_exact(k, bits, m)
        tot = 0
        for T in range(64):
            if not N[T]:
                continue
            lv = {o: pat[k - 6 + o] for o in range(6) if (T >> o) & 1}
            s2, s6 = sign_sums_single(k, lv)
            tot += N[T] * (s2 if which == '26' else s6)
        return tot
    return W_small(k, pat, bits, m, which)


def head_masks(k, bp):
    idx = list(range(k - 4))
    for zeros in itertools.combinations(idx, bp - 1):
        bits = [1] * (k - 4)
        for z in zeros:
            bits[z] = 0
        yield tuple(bits)


def expand_points_k(k, surv):
    """Group survivor points by (mask, m) -> list of last-six codes."""
    groups = {}
    comp_cache = {}
    for last4, key, m in surv:
        case, y, b, bp, B, mult = key
        w = 1 if case in ('11', '01b1', '01') else 0
        x = 1 if case in ('11', '10') else 0
        tail = (w, x, y)
        if last4 not in comp_cache:
            rest = [v for v in range(1, k + 1) if v not in last4]
            codes = []
            for a in rest:
                for bb in rest:
                    if bb == a:
                        continue
                    vals = (a, bb) + tuple(last4)
                    code = 0
                    for o in range(6):
                        code |= vals[o] << (5 * (5 - o))
                    codes.append(code)
            comp_cache[last4] = codes
        codes = comp_cache[last4]
        for head in head_masks(k, bp):
            mask = head + tail
            gkey = (mask, m)
            lst = groups.get(gkey)
            if lst is None:
                lst = array('i')
                groups[gkey] = lst
            lst.extend(codes)
    return groups


def decode_code(code):
    return tuple((code >> (5 * (5 - o))) & 31 for o in range(6))


def encode_of(vals):
    code = 0
    for o in range(6):
        code |= vals[o] << (5 * (5 - o))
    return code


def build_S_rows(k, codes_set):
    lasts = [decode_code(c) for c in codes_set]
    B = len(lasts)
    arr = np.array(lasts, dtype=np.int64)
    rows26 = np.zeros((B, 64), dtype=np.int64)
    rows46 = np.zeros((B, 64), dtype=np.int64)
    for T in range(64):
        offs = [o for o in range(6) if (T >> o) & 1]
        if offs:
            proj = arr[:, offs]
            uniq, inv = np.unique(proj, axis=0, return_inverse=True)
            s2, s6 = sign_sums_batch(k, offs, uniq)
        else:
            uniq = np.zeros((1, 0), dtype=np.int64)
            s2, s6 = sign_sums_batch(k, offs, uniq)
            inv = np.zeros(B, dtype=np.int64)
        rows26[:, T] = s2[inv]
        rows46[:, T] = s6[inv]
    out = {}
    for i, c in enumerate(codes_set):
        out[c] = (rows26[i].astype(np.int32), rows46[i].astype(np.int32))
    return out


def run_k(k, surv, sample_exact=0, rng=None):
    if k <= 5:
        both0 = []
        for last4, key, m in surv:
            case, y, b, bp, B, mult = key
            if k == 4:
                bits = (1 if case in ('11', '01b1', '01') else 0,
                        1 if case in ('11', '10') else 0, y)
                for pat in itertools.permutations(range(1, k + 1)):
                    if pat[-4:] != last4:
                        continue
                    w26 = W_small(k, pat, bits, m, '26')
                    w46 = W_small(k, pat, bits, m, '46')
                    if w26 == 0 and w46 == 0:
                        both0.append((pat, bits, m))
            else:
                w = 1 if case in ('11', '01b1', '01') else 0
                x = 1 if case in ('11', '10') else 0
                for head in head_masks(k, bp):
                    bits = head + (w, x, y)
                    for pat in itertools.permutations(range(1, k + 1)):
                        if pat[-4:] != last4:
                            continue
                        w26 = W_small(k, pat, bits, m, '26')
                        w46 = W_small(k, pat, bits, m, '46')
                        if w26 == 0 and w46 == 0:
                            both0.append((pat, bits, m))
        return {'k': k, 'points': None, 'bothzero_exact': both0}
    groups = expand_points_k(k, surv)
    codes_set = set()
    for lst in groups.values():
        codes_set.update(lst)
    Srows = build_S_rows(k, list(codes_set))
    by_mask = {}
    for (mask, m), lst in groups.items():
        by_mask.setdefault(mask, []).append((m, lst))
    both0mod = []
    npoints = 0
    exact_checked = 0
    exact_bad = 0
    for mask, mlist in by_mask.items():
        mmax = max(m for m, _ in mlist)
        Nall = dp_all_m_mod(k, mask, mmax)
        for m, lst in mlist:
            Nv = Nall[m]
            codes = list(lst)
            S26 = np.stack([Srows[c][0] for c in codes]).astype(np.int64)
            S46 = np.stack([Srows[c][1] for c in codes]).astype(np.int64)
            w26 = (S26 @ Nv) % PMOD
            w46 = (S46 @ Nv) % PMOD
            npoints += len(codes)
            zero_idx = np.nonzero((w26 == 0) & (w46 == 0))[0]
            for zi in zero_idx:
                both0mod.append((decode_code(codes[int(zi)]), mask, m))
            if sample_exact and rng is not None:
                for _ in range(min(sample_exact, len(codes))):
                    ci = rng.randrange(len(codes))
                    Nex = dp_counts_exact(k, mask, m)
                    ex26 = sum(int(Nex[T]) * int(S26[ci, T]) for T in range(64))
                    ex46 = sum(int(Nex[T]) * int(S46[ci, T]) for T in range(64))
                    exact_checked += 1
                    if (ex26 == 0 and ex46 == 0) != (w26[ci] == 0 and w46[ci] == 0):
                        exact_bad += 1
    both0_exact = []
    seen = set()
    for last6, mask, m in both0mod:
        key = (last6, mask, m)
        if key in seen:
            continue
        seen.add(key)
        Nex = dp_counts_exact(k, mask, m)
        r26, r46 = Srows[encode_of(last6)]
        ex26 = sum(int(Nex[T]) * int(r26[T]) for T in range(64))
        ex46 = sum(int(Nex[T]) * int(r46[T]) for T in range(64))
        if ex26 == 0 and ex46 == 0:
            both0_exact.append(key)
    return {'k': k, 'points': npoints, 'bothzero_mod': len(both0mod),
            'bothzero_exact': both0_exact,
            'exact_sample_checked': exact_checked,
            'exact_sample_bad': exact_bad}


def _self_check():
    """W formula vs full permutation enumeration at n = 6."""
    n = 6

    def phi_pair(sig):
        def cnt(a):
            return sum(1 for j in range(a + 1, n) if sig[j] < sig[a])
        p26 = -1 if (cnt(n - 6) + cnt(n - 2)) & 1 else 1
        p46 = -1 if (cnt(n - 6) + cnt(n - 4)) & 1 else 1
        return p26, p46

    tot = {}
    for sig in itertools.permutations(range(n)):
        p26, p46 = phi_pair(sig)
        for k in (4, 5, 6):
            for J in itertools.combinations(range(n), k):
                vals = [sig[j] for j in J]
                rk = tuple(sum(1 for u in vals if u < v) for v in vals)
                adjm = 0
                for i in range(k - 1):
                    if J[i + 1] == J[i] + 1:
                        adjm |= (1 << i)
                sub = adjm
                while True:
                    e = tot.setdefault((k, rk, sub), [0, 0])
                    e[0] += p26
                    e[1] += p46
                    if sub == 0:
                        break
                    sub = (sub - 1) & adjm
    rng2 = random.Random(106)
    bad = 0
    cases = 0
    for k in (4, 5, 6):
        m = n - k
        pats = list(itertools.permutations(range(1, k + 1)))
        masks = list(itertools.product((0, 1), repeat=k - 1))
        sample = [(rng2.choice(pats), rng2.choice(masks)) for _ in range(60)]
        for pat in pats[:2]:
            for mb in masks:
                sample.append((pat, mb))
        for pat, mb in sample:
            rk = tuple(v - 1 for v in pat)
            sub = sum(b << i for i, b in enumerate(mb))
            want = tot.get((k, rk, sub), [0, 0])
            got26 = W_exact(k, pat, mb, m, '26')
            got46 = W_exact(k, pat, mb, m, '46')
            cases += 1
            if got26 != want[0] or got46 != want[1]:
                bad += 1
                if bad <= 5:
                    print('MISMATCH', k, pat, mb, m, (got26, got46), want)
    print('character-sum formula check (n=6): %d cases, %d mismatches' % (cases, bad), flush=True)
    assert bad == 0

    bad2 = 0
    random.seed(5)
    for _ in range(40):
        k = random.choice((4, 5, 6, 7))
        m = random.randint(0, 3)
        n2 = k + m
        if n2 < 6:
            continue
        bits = tuple(random.randint(0, 1) for _ in range(k - 1))
        want = [0] * 64
        for J in itertools.combinations(range(n2), k):
            if any(bits[i] and J[i + 1] != J[i] + 1 for i in range(k - 1)):
                continue
            T = 0
            for j in J:
                if j >= n2 - 6:
                    T |= 1 << (j - (n2 - 6))
            want[T] += 1
        got = dp_counts_exact(k, bits, m)
        if list(got) != want:
            bad2 += 1
    print('placement DP check: 40 cases, %d mismatches' % bad2, flush=True)
    assert bad2 == 0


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


def _run_one(k):
    _, surv = ROOTS.find_roots_one_k(k)
    rng = random.Random(42 + k)
    st = run_k(k, surv, sample_exact=25, rng=rng)
    return k, st


def main():
    ks = [int(a) for a in sys.argv[1:]] or list(range(4, 18))
    if not all(4 <= k <= 17 for k in ks):
        sys.exit('expected k in 4..17')
    _self_check()
    t0 = time.time()
    results = {}
    todo = [k for k in ks if k != 16]
    with ProcessPoolExecutor(max_workers=min(8, max(1, len(todo))),
                             initializer=_worker_init,
                             initargs=(os.getpid(),)) as ex:
        for k, st in ex.map(_run_one, todo):
            results[k] = st
            print(st, flush=True)
    print('total %.1fs' % (time.time() - t0))
    assert all(not results[k]['bothzero_exact'] for k in results if k >= 6)
    assert all(len(results[k]['bothzero_exact']) == 0 for k in results if k <= 5)
    print('no surviving point has both character sums zero')


if __name__ == '__main__':
    main()
