import sys
sys.set_int_max_str_digits(0)
b, k = 2310, 2309
N = b**k
def leg(p, n):  # v_p(n!) by sum floor(n/p^i)
    s, q = 0, p
    while q <= n: s += n // q; q *= p
    return s
v = {p: leg(p, N) for p in (2, 3, 5, 7, 11)}
Z = min(v.values())
assert Z == v[11]
assert N % 10 == 0
alpha = N // 10 - 1 - Z          # exact convention
print('alpha', alpha, 'alpha_noconv', N // 10 - Z)
assert b <= alpha < b * b and k < b
# smallest k for b=2310 with alpha >= b
for kk in range(1, 2310):
    NN = b**kk
    a = NN // 10 - 1 - leg(11, NN)
    if a >= b: print('min k', kk, a); break
