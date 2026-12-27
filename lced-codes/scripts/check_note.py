# exhaustive check for small n: least number of coordinate transpositions making (C, sigma D) complementary
import itertools
def rref_spaces(q, n, k):
    """all k-dimensional subspaces of F_q^n (q prime) as frozensets of vectors"""
    out = []
    for piv in itertools.combinations(range(n), k):
        free = [(r, c) for r in range(k) for c in range(piv[r] + 1, n) if c not in piv]
        for vals in itertools.product(range(q), repeat=len(free)):
            G = [[0] * n for _ in range(k)]
            for r in range(k): G[r][piv[r]] = 1
            for (r, c), v in zip(free, vals): G[r][c] = v
            out.append(frozenset(tuple(sum(a * G[r][c] for r, a in enumerate(co)) % q for c in range(n))
                                 for co in itertools.product(range(q), repeat=k)))
    return out
def dist(n):
    """transposition distance n - cycles for every permutation"""
    res = []
    for s in itertools.permutations(range(n)):
        seen, cyc = set(), 0
        for i in range(n):
            if i not in seen:
                cyc += 1
                while i not in seen: seen.add(i); i = s[i]
        res.append((n - cyc, s))
    return sorted(res)
for q, N in ((2, 5), (3, 4)):
    for n in range(1, N + 1):
        P, one, pairs, exc = dist(n), (1,) * n, 0, 0
        for k in range(n + 1):
            Cs, Ds = rref_spaces(q, n, k), rref_spaces(q, n, n - k)
            for C in Cs:
                sumC = all(sum(v) % q == 0 for v in C)
                for D in Ds:
                    m, h = len(C & D), 0
                    while m > 1: m //= q; h += 1
                    bad = (one in C and one in D) or (sumC and all(sum(v) % q == 0 for v in D))
                    best = next((d for d, s in P if sum(tuple(v[i] for i in s) in C for v in D) == 1), None)
                    assert best == (None if bad else h), (q, n, C, D, best, h)
                    pairs += 1; exc += bad
        print('q', q, 'n', n, 'pairs', pairs, 'exceptional', exc)
