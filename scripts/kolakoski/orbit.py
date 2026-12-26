"""Direct checks for two conjectures of B. Shen (arXiv:1702.08156) on orbits of C_{m,n}(s, -).
C is computed from Definition 2.2 (positive letters) and Definition 3.6 (letters -1 and n)."""
import itertools
from functools import lru_cache


def C(s, t, n):
    """Definition 2.2 with m = 1."""
    out = []
    for x in t:
        e, c = [], x
        for r in s:
            e += [c] * r
            c = 1 + n - c
        out.append(1 + n - e[-1])
        s = e
    return tuple(out)


def period(f, t):
    u, k = f(t), 1
    while u != t:
        u, k = f(u), k + 1
    return k


@lru_cache(None)
def one(x, t, m, n):
    """Definition 3.6 for a single letter x."""
    if not t:
        return ()
    u = t[1:]
    for _ in range(abs(x)):
        u = one(t[0], u, m, n) if x > 0 else inv(t[0], u, m, n)
    return (m + n - t[0],) + u


@lru_cache(None)
def inv(x, t, m, n):
    if not t:
        return ()
    y, u = m + n - t[0], t[1:]
    for _ in range(abs(x)):
        u = inv(y, u, m, n) if x > 0 else one(y, u, m, n)
    return (y,) + u


# Conjecture 3.4
for n, J in ((2, 5), (4, 5), (6, 4), (8, 4)):
    for j in range(1, J + 1):
        assert period(lambda t: C((1,), t, n), (1,) * (2 * j - 1)) == 2 ** j
print("Conjecture 3.4: ok")

# First argument 1 q: palindromes q of even length, and the smallest q for which the conclusion fails
bad = []
for n in (2, 4):
    for r in (0, 2, 4):
        for q in itertools.product((1, n), repeat=r):
            ok = all(period(lambda t: C((1,) + q, t, n), (1,) * (2 * j - 1)) == 2 ** j for j in (1, 2, 3))
            assert ok or q != q[::-1]
            if not ok:
                bad.append((n, q))
print("palindromes: ok; not palindromes and conclusion false for j <= 3:", bad[:6], len(bad))

# Conjecture 3.7
for n in range(-6, 10, 2):
    for j in range(1, 6):
        v = (n, -1) * (j - 1)
        assert one(-1, (-1,) + v, -1, n) == v + (n,)
        for t in ((-1,) + v, v + (n,)):
            assert period(lambda t: one(-1, t, -1, n), t) == 2 ** j
print("Conjecture 3.7: ok")
