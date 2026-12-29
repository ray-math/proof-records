# Bala's supercongruence for OEIS A361883/A361886, the case m ≥ 4

Hoechang Ray Kim, 2026-12-29.

## Statement

For an integer K ≥ 1 (in particular K = 1, the A361883 family, and K = 2,
the A361886 family), ε = ±1, m ≥ 4, a prime p ≥ 5, and n, r ≥ 1, let

  F(N) = (1/N) Σ_{k=0}^{KN} ε^k (N+2k) C(N+k-1, k)^m.

**Theorem.** v_p(F(np^r) − F(np^{r−1})) ≥ 3r, i.e.
F(np^r) ≡ F(np^{r−1}) (mod p^{3r}) in the p-adic valuation sense.

The statement is Peter Bala's 2023 OEIS comment conjecture for m ≥ 3.
The case m = 3 is prior work (Adamczewski; Lean proof accepted on
Left to Solve, 2026-11-28) and is not claimed here. This note proves
m ≥ 4, in fact for every K ≥ 1 and both signs.

## Proof outline

Split the sum for F(N), N = np^r, by whether p divides k. Terms with
p ∤ k vanish modulo p^{3r} individually, since
v_p C(N+k−1, k) ≥ v_p(N) ≥ r and m ≥ 4. Terms with k = pt match the
corresponding term of F(np^{r−1}) exactly in the weight (N+2k)/N, and
the binomial factors are compared by Jacobsthal's strengthening of
Ljunggren's congruence,
v_p(C(pa, pb)/C(a, b) − 1) ≥ 3 + v_p(ab(a−b)) for p ≥ 5, a > b > 0.
This is not a corollary of Coster's Apéry-like supercongruence: the
weight (N+2k)/N and the truncation KN differ from Coster's form.
See `note.md` for the full proof (in Korean).

## Files

- `note.md` — proof note: theorem, Jacobsthal lemma, termwise
  comparison, and the Coster comparison remark.
- `lean/A361883.lean` — Lean 4 formalization (1,981 lines, no sorry).
  The Jacobsthal lemma itself is proved in the file
  (`jacobsthal_proved`), so the main theorems `main` and `main'` are
  unconditional and depend only on the standard axioms propext,
  Classical.choice, Quot.sound.

## Novelty and prior work

As of 2026-12-29 we could not find a proof of the m ≥ 4 case in the
OEIS entries A361883–A361886, Left to Solve (whose accepted proofs and
reviews cover m = 3 only and explicitly exclude the m ≥ 3
generalization), arXiv, Zenodo, SSRN, GitHub, or Formal Conjectures.
One gap: Palomar could only be checked through web-index search, not
its internal search. "Not found" is not a claim that no proof exists;
the novelty claim is limited to the m ≥ 4 proof. Numerical check:
m = 3..8, K = 1, 2, both signs, p = 5, 7, 11, n = 1..3, r = 1, 2 all
satisfy the congruence, with excess valuation 0 in the tight cases.
