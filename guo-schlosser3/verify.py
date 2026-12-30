"""Numerical/symbolic checks for Guo-Schlosser Conjecture 3, d=3 slice.
1) Parametric sum vanishes at a=q^n and a=q^{-n} for n=5 (exact rational in q).
2) Original sum numerator divisible by Phi_n(q)^2 for n=5,11,17,23,35
   (computed in the ring Q(q) via polynomial arithmetic mod Phi_n^2,
    inverting denominator factors modulo Phi_n^2).
3) q-Saalschutz formula sanity check at random complex values.
"""
import sympy as sp
q, a = sp.symbols('q a')

def poch(x, Q, k):
    p = 1
    for j in range(k):
        p *= 1 - x * Q**j
    return sp.expand(p)

def S_param(n, aval):
    Q = q**6
    tot = 0
    for k in range(n):
        num = poch(a**-5*q, Q, k) * poch(a**-2*q**2, Q, k) * poch(a**3*q**3, Q, k)
        den = poch(Q, Q, k)**2 * poch(a**-4*Q, Q, k)
        tot += num/den * q**(6*k)
    return sp.simplify(tot.subs(a, aval))

for aval in [q**5, q**-5]:
    print('S_param n=5 a=', aval, '->', S_param(5, aval))

def original_mod(n):
    phi = sp.cyclotomic_poly(n, q)
    mod = sp.Poly(phi**2, q)
    def red(poly):
        return sp.rem(sp.Poly(sp.expand(poly), q), mod)
    def mul(x, y):
        return sp.rem(x * y, mod)
    # term_k built incrementally modulo Phi_n^2; denominator factors inverted mod Phi_n^2
    term = sp.Poly(1, q)
    total = sp.Poly(1, q)
    for k in range(1, n):
        # ratio term_k/term_{k-1}, j=k-1
        j = k - 1
        num = (1 - q**(1+6*j)) * (1 - q**(2+6*j)) * (1 - q**(3+6*j)) * q**6
        den = (1 - q**(6+6*j))**3
        term = mul(mul(term, red(num)), sp.invert(red(den), mod))
        total = sp.rem(total + term, mod)
    return total

for n in [5, 11, 17, 23, 35]:
    print('original sum mod Phi_%d^2 =' % n, original_mod(n).as_expr())

def poch_c(x, Q, k):
    p = 1 + 0j
    for j in range(k):
        p *= 1 - x * Q**j
    return p

for (Q, s, b, c, d) in [(0.37+0.11j, 4, 1.3-0.2j, -0.7+0.5j, 2.1+0.3j),
                        (0.5, 3, 2.0, -1.0, 3.0)]:
    e = Q**(1-s) * b * c / d
    lhs = sum(poch_c(Q**-s, Q, k) * poch_c(b, Q, k) * poch_c(c, Q, k)
              / (poch_c(d, Q, k) * poch_c(e, Q, k) * poch_c(Q, Q, k)) * Q**k
              for k in range(s+1))
    rhs = (poch_c(d/b, Q, s) * poch_c(d/c, Q, s)
           / (poch_c(d, Q, s) * poch_c(d/(b*c), Q, s)))
    print('q-Saalschutz check |lhs-rhs| =', abs(lhs-rhs))
