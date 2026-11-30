import math, json, sys
from fractions import Fraction

R = 61          # r = 0..60
DMAX = 100

def system(d):
    S = [(i, j) for i in range(d) for j in range(d) if math.gcd(math.gcd(i, j), d) == 1]
    U = [c for c in range(1, d) if math.gcd(c, d) == 1]
    orb = {}
    for x in S:
        if x in orb: continue
        o = sorted({((c * x[0]) % d, (c * x[1]) % d) for c in U})
        for y in o: orb[y] = o[0]
    reps = sorted(set(orb.values())); idx = {r: k for k, r in enumerate(reps)}
    n = len(reps)
    M = [[0] * n for _ in range(n)]
    for s, (i, j) in enumerate(reps):
        for y in ((i, (i + j) % d), ((i + j) % d, j)): M[idx[orb[y]]][s] += 1
    for x in S:  # lumpability check (orbits.py)
        succ = sorted(idx[orb[y]] for y in ((x[0], (x[0] + x[1]) % d), ((x[0] + x[1]) % d, x[1])))
        i, j = orb[x]
        assert succ == sorted(idx[orb[y]] for y in ((i, (i + j) % d), ((i + j) % d, j))), x
    u = [1 if r[0] == 0 else 0 for r in reps]  # total walks in orbit t sum; i=0 orbit(s) counted wholly
    e = idx[orb[(0, 1)]]
    return reps, M, u, e

def matvec(M, f): return [sum(M[t][s] * f[s] for s in range(len(f))) for t in range(len(M))]

def seq(M, u, e, R):
    f = [0] * len(M); f[e] = 1; out = []
    for _ in range(R):
        out.append(sum(u[k] * f[k] for k in range(len(M))))
        f = matvec(M, f)
    return out

def krylov_relation(M, e0):
    # B^K e0 = sum_{j<K} c_j B^j e0, K minimal (exact echelon as orbits.py)
    basis = []
    def reduce(v, combo):
        v = [Fraction(x) for x in v]; combo = list(combo)
        for p, b, cb in basis:
            if v[p] != 0:
                f = v[p] / b[p]
                v = [a - f * c for a, c in zip(v, b)]
                combo = [a - f * c for a, c in zip(combo + [0] * (len(cb) - len(combo)), cb + [0] * (len(combo) - len(cb)))]
        return v, combo
    k = 0; cur = e0
    while True:
        combo = [Fraction(0)] * k + [Fraction(1)]
        v, combo = reduce(cur, combo)
        piv = next((i for i, x in enumerate(v) if x != 0), None)
        if piv is None: return k, [-c for c in combo[:k]]
        basis.append((piv, v, combo)); k += 1; cur = matvec(M, cur)

def stern_crosscheck(systems):
    # direct s(n) for r<=9, all d<=DMAX
    smax = 2 ** 9
    s = [0, 1]
    while len(s) < smax + 1:
        n = len(s)
        s.append(s[n // 2] if n % 2 == 0 else s[n // 2] + s[n // 2 + 1])
    for d in range(2, DMAX + 1):
        sq = systems[d][4]
        for r in range(0, 10):
            direct = sum(1 for n in range(2 ** r) if s[n] % d == 0)
            assert direct == sq[r], (d, r, direct, sq[r])
    print("direct Stern cross-check r<=9 passed for all d=2..%d" % DMAX, flush=True)

systems = {}
for d in range(2, DMAX + 1):
    reps, M, u, e = system(d)
    systems[d] = (reps, M, u, e, seq(M, u, e, R))
stern_crosscheck(systems)

from collections import defaultdict
groups = defaultdict(list)
for d in range(2, DMAX + 1): groups[tuple(systems[d][4])].append(d)
classes = sorted(sorted(v) for v in groups.values() if len(v) >= 2)
singles = sorted(sorted(v) for v in groups.values() if len(v) == 1)
print("classes (r=0..%d):" % (R - 1), flush=True)
for g in classes: print(" ", g, "first14=", systems[g[0]][4][:14], flush=True)
print("singletons:", [g[0] for g in singles], flush=True)

def certificate(g):
    n1 = len(systems[g[0]][1]); n2 = len(systems[g[1]][1]); N = n1 + n2
    B = [[0] * N for _ in range(N)]
    for off, d in ((0, g[0]), (n1, g[1])):
        M = systems[d][1]
        for t in range(len(M)):
            for s in range(len(M)): B[off + t][off + s] = M[t][s]
    e = [0] * N; e[systems[g[0]][3]] = 1; e[n1 + systems[g[1]][3]] = 1
    u = systems[g[0]][2] + [-x for x in systems[g[1]][2]]
    K, c = krylov_relation(B, e)
    f = list(e); annihilates = True
    for j in range(K):
        if sum(u[t] * f[t] for t in range(N)) != 0: annihilates = False; break
        f = matvec(B, f)
    # verify recurrence propagates zero: seq diff zero for r=0..60 confirmed; check B^K relation applied
    diff = [systems[g[0]][4][r] - systems[g[1]][4][r] for r in range(R)]
    singleK = []
    for d in g:
        e0 = [0] * len(systems[d][1]); e0[systems[d][3]] = 1
        singleK.append(krylov_relation(systems[d][1], e0)[0])
    return {"class": g, "K": K, "K_single": singleK,
            "coeffs": [str(x) for x in c],
            "coeffs_int": [int(x) if x.denominator == 1 else None for x in c],
            "integral": all(x.denominator == 1 for x in c),
            "annihilates_uBje": annihilates,
            "diff_zero_r0_60": all(x == 0 for x in diff),
            "first_values": systems[g[0]][4][:14]}

certs = []
for g in classes:
    cert = certificate(g); certs.append(cert)
    print("cert", g, "K=", cert["K"], "singles=", cert["K_single"], "int=", cert["integral"],
          "annihilates=", cert["annihilates_uBje"], "coeffs=", cert["coeffs"], flush=True)

out = {"R": R, "DMAX": DMAX, "classes": classes,
       "singletons": [g[0] for g in singles],
       "seq0_first14": {str(d): systems[d][4][:14] for d in range(2, DMAX + 1)},
       "seq0_full": {str(d): systems[d][4] for d in range(2, DMAX + 1)},
       "certs": certs}
with open(sys.argv[1], "w") as fh: json.dump(out, fh, indent=1)
print("wrote", sys.argv[1], flush=True)
