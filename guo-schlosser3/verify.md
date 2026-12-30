# Adversarial verification

Date: 2026-12-30. Target: proof.md. Conclusion: no fatal gap; the proof
is correct. Minor exposition fixes suggested by the review (Laurent vs
polynomial wording, renaming the cleared numerator, clearing the Laurent
denominator in the Phi_n divisibility step, Phi_n(0) = 1) were applied.

Checks performed independently of the proof text:

- The cited q-Pfaff–Saalschütz formula matches DLMF 17.7.4; balance
  condition, termination indices s = 5m+4 (a = q^n) and s = 3m+2
  (a = q^{-n}), zero-factor positions 2m+1 < 5m+4 and m < 3m+2, and
  denominator nonvanishing (mod-3 argument) all recomputed.
- The deduction of Phi_n(q)^2 (common denominator, clearing powers of a,
  the P_1 argument, coprimality of D(1, q) with Phi_n) verified step by
  step. No primality of n is used; composite n (e.g. 35) is included.
- Boundary case n = 5 (m = 0, s = n-1 on one side, d/b = 1 on the other)
  checked by exact computation.
- Numerical counterexample attempts failed: verify.py gives the
  parametric sum exactly 0 at a = q^{±5} and the original sum 0 modulo
  Phi_n(q)^2 for n = 5, 11, 17, 23, 35; exact rational evaluation gives
  S(q^{±n}) = 0 for n = 5, 11, 17, 23, 35; negative controls
  n = 7, 13, 19, 25, 31 (not 5 mod 6) are nonzero modulo Phi_n(q)^2,
  so the congruence condition is essential and the test can fail.
