import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# A336687: the bound `f(n) < n` for `n ≥ 1327566`

Here `τ n = σ 0 n` (number of divisors), `σ₁ n = σ 1 n` (sum of divisors),
and `f n = τ (σ₁ n) * σ₁ (τ n)`.

The two uniform estimates
* `τ(n)^4 ≤ 6561 * n`   (`6561 = 9^4`), and
* `σ₁(n)^4 ≤ 3 * n^5`

are proved prime-by-prime from
`ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul`,
using the rational per-prime costs
`Ktau = 81/2, 256/27, 81/25, 16/7, 16/11, 16/13` at `p = 2, 3, 5, 7, 11, 13`
(product `≈ 5091 ≤ 6561`) and `Ksig = 81/32, 256/243` at `p = 2, 3`
(product `8/3 ≤ 3`), cost `1` at all other primes.
Composing gives `f(n)^16 ≤ 3^77 * n^10`, and `1327566^6 > 3^77`,
so `f(n) < n` for `n ≥ 1327566`.
-/

open ArithmeticFunction Finset
open scoped sigma

namespace A336687

/-- `τ n`, the number of divisors of `n`. -/
def tau (n : ℕ) : ℕ := σ 0 n

/-- `σ₁ n`, the sum of divisors of `n`. -/
def sig (n : ℕ) : ℕ := σ 1 n

/-- `f n = τ (σ₁ n) * σ₁ (τ n)`. -/
def f (n : ℕ) : ℕ := tau (sig n) * sig (tau n)

/-- Per-prime cost for `τ`: `(e+1)^4 ≤ Ktau p * p^e` for prime `p`. -/
private def Ktau (p : ℕ) : ℚ :=
  if p = 2 then 81 / 2
  else if p = 3 then 256 / 27
  else if p = 5 then 81 / 25
  else if p = 7 then 16 / 7
  else if p = 11 then 16 / 11
  else if p = 13 then 16 / 13
  else 1

/-- Per-prime cost for `σ₁`: `(∑ i ≤ e, p^i)^4 ≤ Ksig p * p^(5e)` for prime `p`. -/
private def Ksig (p : ℕ) : ℚ :=
  if p = 2 then 81 / 32
  else if p = 3 then 256 / 243
  else 1

private lemma one_le_Ktau (p : ℕ) : 1 ≤ Ktau p := by
  unfold Ktau; split_ifs <;> norm_num

private lemma one_le_Ksig (p : ℕ) : 1 ≤ Ksig p := by
  unfold Ksig; split_ifs <;> norm_num

/-- If a cost function is `≥ 1` everywhere and `= 1` outside a finite set `T`,
its product over any finset is at most its product over `T`. -/
private lemma prod_cost_le {K : ℕ → ℚ} {T : Finset ℕ} {C : ℚ}
    (h1 : ∀ p, 1 ≤ K p) (hT : ∀ p, p ∉ T → K p = 1)
    (hC : ∏ p ∈ T, K p ≤ C) (s : Finset ℕ) : ∏ p ∈ s, K p ≤ C := by
  calc ∏ p ∈ s, K p = ∏ p ∈ s ∩ T, K p := by
        symm
        apply Finset.prod_subset Finset.inter_subset_left
        intro p hp hpnot
        apply hT
        intro hpT
        exact hpnot (Finset.mem_inter.mpr ⟨hp, hpT⟩)
    _ ≤ ∏ p ∈ T, K p :=
        Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
          (fun p _ => zero_le_one.trans (h1 p)) (fun p _ _ => h1 p)
    _ ≤ C := hC

private lemma prod_Ktau_le (s : Finset ℕ) : ∏ p ∈ s, Ktau p ≤ 6561 := by
  apply prod_cost_le (T := {2, 3, 5, 7, 11, 13}) one_le_Ktau _ _ s
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [Ktau, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]
  · norm_num [Ktau, Finset.prod_insert, Finset.prod_singleton]

private lemma prod_Ksig_le (s : Finset ℕ) : ∏ p ∈ s, Ksig p ≤ 3 := by
  apply prod_cost_le (T := {2, 3}) one_le_Ksig _ _ s
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [Ksig, hp.1, hp.2]
  · norm_num [Ksig, Finset.prod_insert, Finset.prod_singleton]

/-- One induction step for the `τ` cost, via a linear ratio bound `e+2 ≤ c*(e+1)`
with `c^4 ≤ p`. -/
private lemma tau_step {p c : ℚ} {e : ℕ} (_hc : 0 ≤ c)
    (hlin : (e : ℚ) + 2 ≤ c * ((e : ℚ) + 1)) (hc4 : c ^ 4 ≤ p) :
    ((e : ℚ) + 2) ^ 4 ≤ p * ((e : ℚ) + 1) ^ 4 := by
  calc ((e : ℚ) + 2) ^ 4 ≤ (c * ((e : ℚ) + 1)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hlin 4
    _ = c ^ 4 * ((e : ℚ) + 1) ^ 4 := by ring
    _ ≤ p * ((e : ℚ) + 1) ^ 4 :=
        mul_le_mul_of_nonneg_right hc4 (by positivity)

/-- Tail induction for the `τ` cost from a checked base exponent `E`. -/
private lemma tau_tail {p K : ℚ} {E : ℕ} (hp : 0 ≤ p)
    (hbase : ((E : ℚ) + 1) ^ 4 ≤ K * p ^ E)
    (hstep : ∀ e ≥ E, ((e : ℚ) + 2) ^ 4 ≤ p * ((e : ℚ) + 1) ^ 4) :
    ∀ e ≥ E, ((e : ℚ) + 1) ^ 4 ≤ K * p ^ e := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact hbase
  | succ e he ih =>
      have hcast : ((e + 1 : ℕ) : ℚ) + 1 = (e : ℚ) + 2 := by push_cast; ring
      rw [hcast]
      calc ((e : ℚ) + 2) ^ 4 ≤ p * ((e : ℚ) + 1) ^ 4 := hstep e he
        _ ≤ p * (K * p ^ e) := mul_le_mul_of_nonneg_left ih hp
        _ = K * p ^ (e + 1) := by ring

/-- The `τ` cost at one prime, given a base exponent `E`, a ratio constant `c`,
and the finitely many small exponents checked directly. -/
private lemma tau_prime_of {p : ℕ} {K c : ℚ} {E : ℕ}
    (hK : Ktau p = K)
    (hbase : ((E : ℚ) + 1) ^ 4 ≤ K * (p : ℚ) ^ E)
    (hc : 0 ≤ c) (hc4 : c ^ 4 ≤ (p : ℚ))
    (hlin : ∀ e ≥ E, (e : ℚ) + 2 ≤ c * ((e : ℚ) + 1))
    (hsmall : ∀ e < E, ((e : ℚ) + 1) ^ 4 ≤ K * (p : ℚ) ^ e)
    (e : ℕ) : ((e : ℚ) + 1) ^ 4 ≤ Ktau p * (p : ℚ) ^ e := by
  rw [hK]
  rcases (show E ≤ e ∨ e < E by omega) with he | he
  · exact tau_tail (by positivity) hbase
      (fun e he => tau_step hc (hlin e he) hc4) e he
  · exact hsmall e he

/-- Per-prime `τ` cost: `(e+1)^4 ≤ Ktau p * p^e`. -/
private lemma tau_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((e : ℚ) + 1) ^ 4 ≤ Ktau p * (p : ℚ) ^ e := by
  by_cases h2 : p = 2
  · subst h2
    refine tau_prime_of (K := 81 / 2) (c := 7 / 6) (E := 5) (by norm_num [Ktau])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ e
    · intro e he
      have he' : (5 : ℚ) ≤ e := by exact_mod_cast he
      linarith
    · intro e he
      interval_cases e <;> norm_num
  by_cases h3 : p = 3
  · subst h3
    refine tau_prime_of (K := 256 / 27) (c := 5 / 4) (E := 3) (by norm_num [Ktau])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ e
    · intro e he
      have he' : (3 : ℚ) ≤ e := by exact_mod_cast he
      linarith
    · intro e he
      interval_cases e <;> norm_num
  by_cases h5 : p = 5
  · subst h5
    refine tau_prime_of (K := 81 / 25) (c := 4 / 3) (E := 2) (by norm_num [Ktau])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ e
    · intro e he
      have he' : (2 : ℚ) ≤ e := by exact_mod_cast he
      linarith
    · intro e he
      interval_cases e <;> norm_num
  by_cases h7 : p = 7
  · subst h7
    refine tau_prime_of (K := 16 / 7) (c := 3 / 2) (E := 1) (by norm_num [Ktau])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ e
    · intro e he
      have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
      linarith
    · intro e he
      interval_cases e
      norm_num
  by_cases h11 : p = 11
  · subst h11
    refine tau_prime_of (K := 16 / 11) (c := 3 / 2) (E := 1) (by norm_num [Ktau])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ e
    · intro e he
      have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
      linarith
    · intro e he
      interval_cases e
      norm_num
  by_cases h13 : p = 13
  · subst h13
    refine tau_prime_of (K := 16 / 13) (c := 3 / 2) (E := 1) (by norm_num [Ktau])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ e
    · intro e he
      have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
      linarith
    · intro e he
      interval_cases e
      norm_num
  · -- Remaining primes are `≥ 17`, where cost `1` works.
    have hp17 : 17 ≤ p := by
      by_contra h
      push Not at h
      have h2' := hp.two_le
      interval_cases p <;> norm_num at *
    refine tau_prime_of (K := 1) (c := 2) (E := 0) ?_ (by norm_num)
      (by norm_num) ?_ ?_ ?_ e
    · simp [Ktau, h2, h3, h5, h7, h11, h13]
    · have h : (17 : ℚ) ≤ p := by exact_mod_cast hp17
      nlinarith
    · intro e _
      have he' : (0 : ℚ) ≤ e := by positivity
      linarith
    · intro e he
      omega

/-- The `σ₁` cost at one prime, reduced to the numeric condition
`p^4 ≤ (p-1)^4 * K * p^e`, using `(p-1) * ∑ i ≤ e, p^i ≤ p^(e+1)`. -/
private lemma sig_aux {p K : ℚ} {e : ℕ} (hp : 2 ≤ p)
    (hcond : p ^ 4 ≤ (p - 1) ^ 4 * K * p ^ e) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) ^ 4 ≤ K * p ^ (5 * e) := by
  set S := ∑ i ∈ Finset.range (e + 1), p ^ i with hSdef
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => pow_nonneg (by linarith) i
  have hle : (p - 1) * S ≤ p ^ (e + 1) := by
    have h := geom_sum_mul_add (p - 1) (e + 1)
    simp only [sub_add_cancel] at h
    rw [mul_comm]
    linarith
  have h4 : ((p - 1) * S) ^ 4 ≤ (p ^ (e + 1)) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hS) hle 4
  refine le_of_mul_le_mul_left ?_ (pow_pos (by linarith : (0 : ℚ) < p - 1) 4)
  calc (p - 1) ^ 4 * S ^ 4 = ((p - 1) * S) ^ 4 := by ring
    _ ≤ (p ^ (e + 1)) ^ 4 := h4
    _ = p ^ (4 * e) * p ^ 4 := by
        have h : (e + 1) * 4 = 4 * e + 4 := by ring
        rw [← pow_mul, h, pow_add]
    _ ≤ p ^ (4 * e) * ((p - 1) ^ 4 * K * p ^ e) :=
        mul_le_mul_of_nonneg_left hcond (pow_nonneg (by linarith) _)
    _ = (p - 1) ^ 4 * (K * p ^ (5 * e)) := by
        rw [show 5 * e = 4 * e + e by ring, pow_add]; ring

/-- Per-prime `σ₁` cost: `(∑ i ≤ e, p^i)^4 ≤ Ksig p * p^(5e)`. -/
private lemma sig_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) ^ 4 ≤ Ksig p * (p : ℚ) ^ (5 * e) := by
  by_cases h2 : p = 2
  · subst h2
    rcases (show 3 ≤ e ∨ e < 3 by omega) with he | he
    · have hK : Ksig 2 = 81 / 32 := by norm_num [Ksig]
      rw [hK]
      refine sig_aux (by norm_num) ?_
      have h8 : (8 : ℚ) ≤ 2 ^ e := by
        calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
          _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
      nlinarith [h8]
    · interval_cases e <;> norm_num [Ksig, Finset.sum_range_succ]
  by_cases h3 : p = 3
  · subst h3
    rcases (show 2 ≤ e ∨ e < 2 by omega) with he | he
    · have hK : Ksig 3 = 256 / 243 := by norm_num [Ksig]
      rw [hK]
      refine sig_aux (by norm_num) ?_
      have h9 : (9 : ℚ) ≤ 3 ^ e := by
        calc (9 : ℚ) = (3 : ℚ) ^ 2 := by norm_num
          _ ≤ 3 ^ e := pow_le_pow_right₀ (by norm_num) he
      nlinarith [h9]
    · interval_cases e <;> norm_num [Ksig, Finset.sum_range_succ]
  · -- Remaining primes are `≥ 5`, where cost `1` works.
    have hp5 : 5 ≤ p := by
      by_contra h
      push Not at h
      have h2' := hp.two_le
      interval_cases p <;> norm_num at *
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [Ksig, h2, h3]
    · have hK : Ksig p = 1 := by simp [Ksig, h2, h3]
      rw [hK]
      have hp5' : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      refine sig_aux (by linarith) ?_
      have hpe : (p : ℚ) ≤ (p : ℚ) ^ e := by
        calc (p : ℚ) = (p : ℚ) ^ 1 := by ring
          _ ≤ (p : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he
      have hkey : (p : ℚ) ^ 3 ≤ ((p : ℚ) - 1) ^ 4 := by
        nlinarith [mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 5 by linarith)
            (show (0 : ℚ) ≤ (p : ℚ) ^ 3 by positivity),
          mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 5 by linarith)
            (show (0 : ℚ) ≤ (p : ℚ) + 5 by linarith),
          sq_nonneg ((p : ℚ) - 2)]
      calc (p : ℚ) ^ 4 = (p : ℚ) * (p : ℚ) ^ 3 := by ring
        _ ≤ (p : ℚ) * ((p : ℚ) - 1) ^ 4 :=
            mul_le_mul_of_nonneg_left hkey (by linarith)
        _ ≤ (p : ℚ) ^ e * ((p : ℚ) - 1) ^ 4 :=
            mul_le_mul_of_nonneg_right hpe (by positivity)
        _ = ((p : ℚ) - 1) ^ 4 * 1 * (p : ℚ) ^ e := by ring

/-- `τ(n)^4 ≤ 6561 * n` for `n > 0`. -/
theorem tau_pow4 : ∀ n, 0 < n → (σ 0 n) ^ 4 ≤ 6561 * n := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hprod_cast : ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) = (n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have htau_prod : (σ 0 n : ℚ)
      = ∏ p ∈ n.primeFactors, ((n.factorization p : ℚ) + 1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
    push_cast
    apply Finset.prod_congr rfl
    intro p _
    simp
  have hQ : (σ 0 n : ℚ) ^ 4 ≤ 6561 * (n : ℚ) := by
    calc (σ 0 n : ℚ) ^ 4
        = ∏ p ∈ n.primeFactors, ((n.factorization p : ℚ) + 1) ^ 4 := by
          rw [htau_prod, Finset.prod_pow]
      _ ≤ ∏ p ∈ n.primeFactors, Ktau p * (p : ℚ) ^ (n.factorization p) :=
          Finset.prod_le_prod₀ (fun p _ => by positivity)
            (fun p hp => tau_prime (Nat.prime_of_mem_primeFactors hp) _)
      _ = (∏ p ∈ n.primeFactors, Ktau p) * (n : ℚ) := by
          rw [Finset.prod_mul_distrib, hprod_cast]
      _ ≤ 6561 * (n : ℚ) :=
          mul_le_mul_of_nonneg_right (prod_Ktau_le _) (by positivity)
  exact_mod_cast hQ

/-- `σ₁(n)^4 ≤ 3 * n^5` for `n > 0`. -/
theorem sig_pow4 : ∀ n, 0 < n → (σ 1 n) ^ 4 ≤ 3 * n ^ 5 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hprod_cast : ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) = (n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hsig_prod : (σ 1 n : ℚ)
      = ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
    push_cast
    apply Finset.prod_congr rfl
    intro p _
    simp
  have hQ : (σ 1 n : ℚ) ^ 4 ≤ 3 * (n : ℚ) ^ 5 := by
    calc (σ 1 n : ℚ) ^ 4
        = ∏ p ∈ n.primeFactors,
            (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) ^ 4 := by
          rw [hsig_prod, Finset.prod_pow]
      _ ≤ ∏ p ∈ n.primeFactors, Ksig p * (p : ℚ) ^ (5 * n.factorization p) :=
          Finset.prod_le_prod₀
            (fun p _ => pow_nonneg (Finset.sum_nonneg fun i _ => by positivity) 4)
            (fun p hp => sig_prime (Nat.prime_of_mem_primeFactors hp) _)
      _ = (∏ p ∈ n.primeFactors, Ksig p) * (n : ℚ) ^ 5 := by
          rw [Finset.prod_mul_distrib]
          congr 1
          calc ∏ p ∈ n.primeFactors, (p : ℚ) ^ (5 * n.factorization p)
              = ∏ p ∈ n.primeFactors, ((p : ℚ) ^ (n.factorization p)) ^ 5 :=
                Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
            _ = (∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p)) ^ 5 :=
                Finset.prod_pow _ _ _
            _ = (n : ℚ) ^ 5 := by rw [hprod_cast]
      _ ≤ 3 * (n : ℚ) ^ 5 :=
          mul_le_mul_of_nonneg_right (prod_Ksig_le _) (by positivity)
  exact_mod_cast hQ

/-- `f(n) < n` for `n ≥ 1327566`, via `f(n)^16 ≤ 3^77 * n^10 < n^16`. -/
theorem f_lt : ∀ n, 1327566 ≤ n → f n < n := by
  intro n hn
  have hn0 : 0 < n := by omega
  have hsig_pos : 0 < σ 1 n := sigma_pos 1 n (by omega)
  have htau_pos : 0 < σ 0 n := sigma_pos 0 n (by omega)
  have hA : (σ 0 (σ 1 n)) ^ 4 ≤ 6561 * σ 1 n := tau_pow4 _ hsig_pos
  have hB : (σ 1 n) ^ 4 ≤ 3 * n ^ 5 := sig_pow4 n hn0
  have hC : (σ 0 n) ^ 4 ≤ 6561 * n := tau_pow4 n hn0
  have hD : (σ 1 (σ 0 n)) ^ 4 ≤ 3 * (σ 0 n) ^ 5 := sig_pow4 _ htau_pos
  have hA16 : (σ 0 (σ 1 n)) ^ 16 ≤ 3 ^ 33 * n ^ 5 := by
    calc (σ 0 (σ 1 n)) ^ 16 = ((σ 0 (σ 1 n)) ^ 4) ^ 4 := by ring
      _ ≤ (6561 * σ 1 n) ^ 4 := Nat.pow_le_pow_left hA 4
      _ = 6561 ^ 4 * (σ 1 n) ^ 4 := by ring
      _ ≤ 6561 ^ 4 * (3 * n ^ 5) := Nat.mul_le_mul_left _ hB
      _ = 3 ^ 33 * n ^ 5 := by ring
  have hD16 : (σ 1 (σ 0 n)) ^ 16 ≤ 3 ^ 44 * n ^ 5 := by
    calc (σ 1 (σ 0 n)) ^ 16 = ((σ 1 (σ 0 n)) ^ 4) ^ 4 := by ring
      _ ≤ (3 * (σ 0 n) ^ 5) ^ 4 := Nat.pow_le_pow_left hD 4
      _ = 81 * ((σ 0 n) ^ 4) ^ 5 := by ring
      _ ≤ 81 * (6561 * n) ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC 5)
      _ = 3 ^ 44 * n ^ 5 := by ring
  have h16 : (f n) ^ 16 ≤ 3 ^ 77 * n ^ 10 := by
    calc (f n) ^ 16 = (σ 0 (σ 1 n)) ^ 16 * (σ 1 (σ 0 n)) ^ 16 := by
          rw [show f n = σ 0 (σ 1 n) * σ 1 (σ 0 n) from rfl, mul_pow]
      _ ≤ (3 ^ 33 * n ^ 5) * (3 ^ 44 * n ^ 5) := Nat.mul_le_mul hA16 hD16
      _ = 3 ^ 77 * n ^ 10 := by ring
  have hbig : 3 ^ 77 < n ^ 6 := by
    calc (3 : ℕ) ^ 77 < 1327566 ^ 6 := by norm_num
      _ ≤ n ^ 6 := Nat.pow_le_pow_left hn 6
  have hlt : (f n) ^ 16 < n ^ 16 := by
    calc (f n) ^ 16 ≤ 3 ^ 77 * n ^ 10 := h16
      _ < n ^ 6 * n ^ 10 :=
          mul_lt_mul_of_pos_right hbig (pow_pos hn0 10)
      _ = n ^ 16 := by rw [← pow_add]
  by_contra h
  push Not at h
  exact absurd (Nat.pow_le_pow_left h 16) (not_le.mpr hlt)

end A336687
