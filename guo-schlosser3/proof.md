# Guo–Schlosser Conjecture 3, the case d = 3

Author: Hoechang Ray Kim

## Statement

Conjecture 3 of Guo and Schlosser, "Some new q-congruences for truncated
basic hypergeometric series", Symmetry 11 (2019), 268 (arXiv:1901.07962),
asserts for integers d > 3 and n > 1 with n ≡ -1 (mod d(d+1)/2) that

  sum_{k=0}^{n-1} (q, q^2, ..., q^d; q^{d(d+1)/2})_k
                  / (q^{d(d+1)/2}; q^{d(d+1)/2})_k^d
                  * q^{d(d+1)k/2}  ≡ 0  (mod Phi_n(q)^2),

where (a; Q)_k = (1-a)(1-aQ)...(1-aQ^{k-1}) and Phi_n is the n-th
cyclotomic polynomial. The authors state that they are not able to prove
Conjectures 3 and 4 even for d = 3 (only the modulus Phi_n(q) case).

We prove the case d = 3:

**Theorem.** Let n > 1 with n ≡ 5 (mod 6). Then

  S := sum_{k=0}^{n-1} (q, q^2, q^3; q^6)_k / (q^6; q^6)_k^3 * q^{6k}
       ≡ 0  (mod Phi_n(q)^2),

in the sense that, writing S as a quotient of polynomials in q with
denominator coprime to Phi_n(q), the numerator is divisible by Phi_n(q)^2.

The general case d > 3 is not claimed.

## Proof

Write Q = q^6 and n = 6m + 5 with m >= 0. We use creative microscoping
with an asymmetric insertion of the parameter a. Consider

  S(a) := sum_{k=0}^{n-1}
            (a^{-5} q, a^{-2} q^2, a^3 q^3; Q)_k
            / [ (Q; Q)_k^2 (a^{-4} Q; Q)_k ] * Q^k.

At a = 1 this is S. In basic hypergeometric notation S(a) is the
truncation to k <= n-1 of
3phi2[a^{-5}q, a^{-2}q^2, a^3 q^3; Q, a^{-4}Q; Q, Q].
We show S(q^n) = S(q^{-n}) = 0 as rational functions of q, by the
q-Pfaff–Saalschütz summation

  3phi2[Q^{-s}, b, c; d, Q^{1-s} b c / d; Q, Q]
      = (d/b, d/c; Q)_s / (d, d/(bc); Q)_s        (s >= 0 integer)   (*)

(see e.g. DLMF 17.7.4, with base Q).

### Vanishing at a = q^n

The numerator parameters become
  q^{1-5n} = Q^{-(5n-1)/6},   q^{2-2n},   q^{3+3n},
so with s = (5n-1)/6 = 5m+4 the series terminates: terms with k > s
vanish, and s <= n-1 = 6m+4, so the truncation at n-1 equals the full
terminating sum. The denominator parameters are Q and d := q^{6-4n}.
With b = q^{2-2n} and c = q^{3+3n} one checks
  Q^{1-s} b c / d = Q
(exponents: 6(1-s) + (2-2n) + (3+3n) - (6-4n) = 5 + 5n - 6s = 6),
so (*) applies with this d, b, c. Moreover
  d/b = q^{4-2n} = Q^{-(2m+1)},
and 0 <= 2m+1 < s = 5m+4, so the factor (d/b; Q)_s contains the factor
1 - Q^{-(2m+1)} Q^{2m+1} = 0. The denominator in (*) is nonzero:
(d; Q)_s has factors 1 - q^{6-4n+6j} (0 <= j < s), and 6-4n+6j = 0
would give 3j = 2n-3, impossible modulo 3 since n ≡ 2 (mod 3);
and d/(bc) = q^{1-5n} = Q^{-s}, so (d/(bc); Q)_s = (Q^{-s}; Q)_s has
factors 1 - Q^{j-s} with j < s, all nonzero in Q(q). Also the
denominators of the individual summands at a = q^n are nonzero
in Q(q): (Q; Q)_k is nonzero, and (a^{-4}Q; Q)_k at a = q^n has
factors 1 - q^{6-4n+6j}, nonzero by the same modulo-3 observation.
Hence S(q^n) = 0.

### Vanishing at a = q^{-n}

The numerator parameters become
  q^{1+5n},   q^{2+2n},   q^{3-3n} = Q^{-(n-1)/2},
so with s = (n-1)/2 = 3m+2 the series terminates and s <= n-1.
The denominator parameters are Q and d := q^{6+4n}. With
b = q^{1+5n} and c = q^{2+2n} one checks Q^{1-s} b c / d = Q
(exponents: 6(1-s) + (1+5n) + (2+2n) - (6+4n) = 3 + 3n - 6s = 6),
so (*) applies. Moreover d/b = q^{5-n} = Q^{-m} and 0 <= m < s = 3m+2,
so (d/b; Q)_s contains the factor 1 - Q^{-m} Q^{m} = 0. The
denominator in (*) is nonzero: (d; Q)_s has factors 1 - q^{6+4n+6j}
with positive exponents, and d/(bc) = q^{3-3n} = Q^{-s} as before.
The summand denominators at a = q^{-n} are likewise nonzero
elements of Q(q). Hence S(q^{-n}) = 0.

### From the two specializations to Phi_n(q)^2

Put S(a) over the common denominator
  D(a, q) = (Q; Q)_{n-1}^2 (a^{-4} Q; Q)_{n-1},
which is a multiple of each summand denominator. Then
S(a) = P(a, q) / D(a, q) with P Laurent in a and polynomial in q;
replacing P by P~ := a^N P for a suitable N we may assume P~ is a
polynomial in a and q; this does not affect the value at a = 1, nor
the vanishing at a = q^{±n} (up to the nonzero factor q^{±nN}).
The denominator D(q^{±n}, q) is nonzero in Q(q) by the checks above,
so P~(q^n, q) = P~(q^{-n}, q) = 0 in Q(q). We write P for P~ below.

Since a - q^n is monic in a, P(a, q) = (a - q^n) P_1(a, q) with
P_1 a polynomial in a and q. Evaluating at a = q^{-n} gives
(q^{-n} - q^n) P_1(q^{-n}, q) = 0, hence P_1(q^{-n}, q) = 0.
Writing P_1(a, q) - P_1(q^{-n}, q) = (a - q^{-n}) R(a, q) with R
having coefficients in Z[q, q^{-1}] and multiplying by q^n gives
  q^n P_1(1, q) = (q^n - 1) R(1, q),   R(1, q) in Z[q, q^{-1}].
Clearing the Laurent denominator of R(1, q) by a power of q, Phi_n(q)
divides a power of q times P_1(1, q) in Q[q]; since Phi_n divides
q^n - 1 and is coprime to q (Phi_n(0) = 1 for n > 1), Phi_n(q)
divides P_1(1, q) in Q[q], hence in Z[q] as Phi_n is monic. Therefore
  P(1, q) = (1 - q^n) P_1(1, q)
is divisible by Phi_n(q)^2.

Finally D(1, q) = (Q; Q)_{n-1}^3 is coprime to Phi_n(q): its factors
are 1 - q^{6j} for 1 <= j <= n-1, and a primitive n-th root of unity
zeta satisfies zeta^{6j} = 1 only if n | 6j, i.e. n | j since
gcd(n, 6) = 1, which is impossible for j < n; as Phi_n is irreducible, it is coprime to D(1, q). Thus S = P(1, q)/D(1, q)
has numerator divisible by Phi_n(q)^2 after cancelling any common
factor (which is coprime to Phi_n), proving the theorem. ∎

## Remarks

- The insertion exponents (-5, -2, 3) in the numerator and (-4, 0) in
  the denominator are asymmetric; the symmetric insertion used for the
  sibling congruence (q, q, q^4; q^6) in the same paper does not close
  here. The key point is that at each specialization a = q^{±n} a
  different numerator parameter terminates the series, the balance
  condition of q-Saalschütz holds automatically, and a zero factor
  appears in the product side.
- Only d = 3 is proved. For d > 3 the series is a (d)phi(d-1) and
  q-Saalschütz no longer applies directly.

## References

- V. J. W. Guo and M. J. Schlosser, Some new q-congruences for
  truncated basic hypergeometric series, Symmetry 11 (2019), 268.
  arXiv:1901.07962. Conjecture 3 and the remark that Conjectures 3 and
  4 are not proved even for d = 3.
- NIST Digital Library of Mathematical Functions, §17.7.4
  (q-Pfaff–Saalschütz sum). https://dlmf.nist.gov/17.7
- V. J. W. Guo and W. Zudilin, A q-microscope for supercongruences,
  Adv. Math. 346 (2019), 329–358 (creative microscoping).
