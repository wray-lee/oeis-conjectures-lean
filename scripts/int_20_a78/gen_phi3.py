# linear_combination coefficients for Proofs/INT_20_A78/Phi3.lean
import sympy as sp
x, E, k, s, T, S, u, v, t, z, g = sp.symbols('x E k s T S u v t z g')
w = 1 + x + x**2
d = (x - 1)*w

def split(G, e0, wpow):
    """G = cE*(E - e0) + cw*w^wpow ; return (cE, cw)"""
    G = sp.expand(G)
    cE, R = sp.div(sp.Poly(G, E), sp.Poly(E - e0, E))
    R = sp.expand(R.as_expr())
    assert sp.Poly(R, E).degree() <= 0
    q, r = sp.div(sp.Poly(R, x), sp.Poly(sp.expand(w**wpow), x))
    assert r.is_zero, ('remainder', sp.factor(r.as_expr()))
    return sp.factor(cE.as_expr()), sp.expand(q.as_expr())

def lean(e):
    s_ = str(e).replace('**', '^')
    return s_

# step P(3k+4): E = x^(3(k+1)), m = k+1
e0 = 1 + (k+1)*d
G = (1 + E*x + E**2*x**2)*s*(T*(1 - x**3) - 2) - (E*x + E**2*x**2)*S*w - (S + (3*k+4)*(-2)*s)*w
print('P4:', [lean(c) for c in split(G, e0, 2)])
# step P(3k+5): A_{3(k+1)+2} P(3k+4) - B P(3k+2), P(3k+4) = S1 w, P(3k+2) = 0
S1 = sp.Symbol('S1')
G = (1 + E*x**2 + E**2*x**4)*S1*w - 0
print('P5:', [lean(c) for c in split(G, e0, 2)])
# step P(3k+6): E2 = x^(3(k+2)); P(3k+6) = A P(3k+5) - B P(3k+3) = -(E2 + E2^2) s (T(1-x^3)-2)
e02 = 1 + (k+2)*d
G = -(E + E**2)*s*(T*(1 - x**3) - 2) - (-2)*s*((T + 3*(k+2))*(1 - x**3) - 2)
print('P6:', [lean(c) for c in split(G, e02, 2)])
# x3m step: E = x^(3m) = 1 + m d  =>  E*x^3 = 1 + (m+1) d
m = sp.Symbol('m')
G = E*x**3 - (1 + (m+1)*d)
print('x3m:', [lean(c) for c in split(G, 1 + m*d, 2)])
# base: P2 = w*(1+x^2+x^4) = 0 ; P3 = -(x^3+x^6) (A3*0) = 1 - 3x^3
print('base2:', lean(sp.div(sp.Poly(sp.expand(w*(1+x**2+x**4)), x), sp.Poly(sp.expand(w**2), x))[0].as_expr()))
print('base3:', lean(sp.div(sp.Poly(sp.expand(-(x**3+x**6) - (3*(1-x**3) - 2)), x), sp.Poly(sp.expand(w**2), x))[0].as_expr()))
# A_{3m+2} + (3m+2) x w  divisible by w^2 (E = x^(3m) = 1 + m d)
G = 1 + E*x**2 + E**2*x**4 + (3*m+2)*x*w
print('A2:', [lean(c) for c in split(G, 1 + m*d, 2)])
# R3 step: hA: A = -(3k+5) x w + w^2 u ; hP4: P4 = S1 w + w^2 v ; hB: B = -1 + w t ; hP2: P2 = g x w^2 + w^3 z
A = -(3*k+5)*x*w + w**2*u; P4 = S1*w + w**2*v; B = -1 + w*t; P2 = g*x*w**2 + w**3*z
G = sp.expand(A*P4 - B*P2 - (g - (3*k+5)*S1)*x*w**2)
q, r = sp.div(sp.Poly(G, x), sp.Poly(sp.expand(w**3), x))
assert r.is_zero
print('R3:', lean(sp.expand(q.as_expr())))
