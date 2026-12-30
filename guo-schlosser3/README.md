# Guo–Schlosser Conjecture 3, the case d = 3

Author: Hoechang Ray Kim. Date: 2026-12-30.

**Result.** For n > 1 with n ≡ 5 (mod 6),

  sum_{k=0}^{n-1} (q, q^2, q^3; q^6)_k / (q^6; q^6)_k^3 * q^{6k}
      ≡ 0 (mod Phi_n(q)^2).

This is the d = 3 case of Conjecture 3 of Guo and Schlosser
(Symmetry 11 (2019), 268; arXiv:1901.07962), who stated they could not
prove Conjectures 3 and 4 even for d = 3. The general case d > 3 is
not claimed.

**Proof.** Creative microscoping with an asymmetric parameter insertion
(numerator exponents -5, -2, 3; denominator exponents -4, 0). At
a = q^{±n} a different numerator parameter terminates the series, the
q-Pfaff–Saalschütz balance condition holds, and the product side
contains a zero factor; the two specializations then give Phi_n(q)^2
at a = 1. See proof.md.

**Novelty.** "Proof not found" level. See novelty.md for places checked
(original paper, Left to Solve item and sibling items opened directly,
LTS repo files, arXiv follow-ups, Zenodo, SSRN, Formal Conjectures,
Palomar, framing literature) and remaining gaps. No priority claim
beyond that search.

**Verification.** Paper proof plus verify.py (parametric sum vanishes
at a = q^{±5} exactly; original sum is 0 modulo Phi_n(q)^2 for
n = 5, 11, 17, 23, 35 by modular polynomial arithmetic; q-Saalschütz
formula sanity check). Adversarial review in verify.md. No Lean
formalization.
