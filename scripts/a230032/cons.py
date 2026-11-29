"""A230032 (n with phi(sigma(n)) + sigma(phi(n)) < n): construct n = 2p, p safe prime with p+1 divisible by
2*3*5*7*11*13*17*19*23 (so phi(3(p+1)) is small), giving a term not divisible by 3 (hence not by 6). Exact check with sympy.
usage: python cons.py TMAX"""
import sys
import psutil
from sympy import isprime, totient, divisor_sigma, factorint
psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
assert len(sys.argv) == 2 and sys.argv[1].isdigit(), __doc__
M = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23
found = []
for t in range(1, int(sys.argv[1])):
    p = M * t - 1
    if not (isprime(p) and isprime((p - 1) // 2)): continue
    n = 2 * p
    v = int(totient(divisor_sigma(n))) + int(divisor_sigma(totient(n)))
    if v < n:
        found.append(n); print("TERM", n, "t", t, "lhs", v, "n%6", n % 6, flush=True)
        if len(found) >= 3: break
print("done", found)
