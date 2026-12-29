import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Factorial

/-!
# A361883/A361886 Bala 합동식 (m ≥ 4) Lean 형식화

`proof.md`의 증명을 형식화한다. 핵심 보조정리인 Jacobsthal 합동식은
`Jacobsthal` 명제로 분리해 본 정리를 먼저 증명하고, 파일 후반에서
Jacobsthal 자체를 증명해 무조건 정리 `main`, `main'`를 얻는다.
-/

namespace A361883

open Finset

/-- `VpGe p t x` : 유리수 `x`의 p진 valuation이 `t` 이상이다.
즉 `x = p^t * (a/b)`, `p ∤ b` 인 정수 `a b`가 있다. -/
def VpGe (p : ℕ) (t : ℤ) (x : ℚ) : Prop :=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ x = (p : ℚ) ^ t * (a / b)

variable {p : ℕ}

lemma vpGe_zero (hp : p.Prime) (t : ℤ) : VpGe p t 0 := by
  refine ⟨0, 1, ?_, by simp⟩
  intro h; exact hp.not_dvd_one (by exact_mod_cast h)

lemma vpGe_of_int (hp : p.Prime) (z : ℤ) : VpGe p 0 (z : ℚ) := by
  refine ⟨z, 1, ?_, by simp⟩
  intro h; exact hp.not_dvd_one (by exact_mod_cast h)

lemma vpGe_of_nat (hp : p.Prime) (n : ℕ) : VpGe p 0 (n : ℚ) := by
  simpa using vpGe_of_int hp (n : ℤ)

lemma VpGe.mono (hp : p.Prime) {s t : ℤ} (hst : s ≤ t) {x : ℚ} (hx : VpGe p t x) :
    VpGe p s x := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s + d := ⟨(t - s).toNat, by omega⟩
  refine ⟨(p : ℤ) ^ d * a, b, hb, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  rw [zpow_add₀ hp0, zpow_natCast]
  push_cast
  ring

lemma VpGe.add (hp : p.Prime) {t : ℤ} {x y : ℚ} (hx : VpGe p t x) (hy : VpGe p t y) :
    VpGe p t (x + y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_, ?_⟩
  · intro h
    have hprime : Prime (p : ℤ) := by
      rw [← Nat.prime_iff_prime_int]; exact hp
    rcases (hprime.dvd_mul.mp h) with h | h
    · exact hb₁ h
    · exact hb₂ h
  · have hb₁' : (b₁ : ℚ) ≠ 0 := by
      rintro h; apply hb₁; simp [Int.cast_eq_zero.mp h]
    have hb₂' : (b₂ : ℚ) ≠ 0 := by
      rintro h; apply hb₂; simp [Int.cast_eq_zero.mp h]
    field_simp
    push_cast
    ring

lemma VpGe.add_min (hp : p.Prime) {s t : ℤ} {x y : ℚ} (hx : VpGe p s x) (hy : VpGe p t y) :
    VpGe p (min s t) (x + y) :=
  (hx.mono hp (min_le_left s t)).add hp (hy.mono hp (min_le_right s t))

lemma VpGe.neg (_hp : p.Prime) {t : ℤ} {x : ℚ} (hx : VpGe p t x) : VpGe p t (-x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨-a, b, hb, by push_cast; ring⟩

lemma VpGe.sub (hp : p.Prime) {t : ℤ} {x y : ℚ} (hx : VpGe p t x) (hy : VpGe p t y) :
    VpGe p t (x - y) := by
  simpa [sub_eq_add_neg] using hx.add hp (hy.neg hp)

lemma VpGe.mul (hp : p.Prime) {s t : ℤ} {x y : ℚ} (hx : VpGe p s x) (hy : VpGe p t y) :
    VpGe p (s + t) (x * y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, ?_, ?_⟩
  · intro h
    have hprime : Prime (p : ℤ) := by
      rw [← Nat.prime_iff_prime_int]; exact hp
    rcases (hprime.dvd_mul.mp h) with h | h
    · exact hb₁ h
    · exact hb₂ h
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    rw [zpow_add₀ hp0]
    push_cast
    ring

lemma VpGe.mul_int (hp : p.Prime) {t : ℤ} {x : ℚ} (hx : VpGe p t x) (z : ℤ) :
    VpGe p t (x * z) := by
  simpa using hx.mul hp (vpGe_of_int hp z)

lemma VpGe.mul_nat (hp : p.Prime) {t : ℤ} {x : ℚ} (hx : VpGe p t x) (n : ℕ) :
    VpGe p t (x * n) := by
  simpa using hx.mul hp (vpGe_of_nat hp n)

lemma VpGe.pow_nat (hp : p.Prime) {t : ℤ} {x : ℚ} (hx : VpGe p t x) (k : ℕ) :
    VpGe p (k * t) (x ^ k) := by
  induction k with
  | zero => simpa using vpGe_of_int hp 1
  | succ k ih =>
    have := ih.mul hp hx
    rw [pow_succ]
    convert this using 2
    push_cast
    ring

lemma vpGe_sum (hp : p.Prime) {ι : Type*} (s : Finset ι) {t : ℤ} {f : ι → ℚ}
    (hf : ∀ i ∈ s, VpGe p t (f i)) : VpGe p t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using vpGe_zero hp t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- 자연수의 valuation만큼은 항상 나눠진다. -/
lemma vpGe_natCast (hp : p.Prime) (n : ℕ) : VpGe p (n.factorization p) (n : ℚ) := by
  refine ⟨(n / p ^ n.factorization p : ℕ), 1, ?_, ?_⟩
  · intro h; exact hp.not_dvd_one (by exact_mod_cast h)
  · have h : (n : ℚ) = (p : ℚ) ^ n.factorization p *
        ((n / p ^ n.factorization p : ℕ) : ℚ) := by
      have hnat := Nat.ordProj_mul_ordCompl_eq_self n p
      have := congrArg (fun m : ℕ => (m : ℚ)) hnat
      push_cast at this
      rw [← this]
    simp only [Int.cast_natCast, Int.cast_one, div_one, zpow_natCast]
    exact h

/-- 분모가 p와 서로소인 유리수는 p진 정수다. -/
lemma VpGe.div_nat_of_not_dvd (hp : p.Prime) {t : ℤ} {x : ℚ} (hx : VpGe p t x)
    {n : ℕ} (hn : ¬ p ∣ n) : VpGe p t (x / n) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  refine ⟨a, b * n, ?_, ?_⟩
  · intro h
    have hprime : Prime (p : ℤ) := by
      rw [← Nat.prime_iff_prime_int]; exact hp
    rcases (hprime.dvd_mul.mp h) with h | h
    · exact hb h
    · apply hn
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  · push_cast
    ring

/-- 자연수 비의 valuation 하한. -/
lemma vpGe_natCast_div (hp : p.Prime) {a b : ℕ} (hb : b ≠ 0) :
    VpGe p ((a.factorization p : ℤ) - b.factorization p) ((a : ℚ) / b) := by
  refine ⟨(a / p ^ a.factorization p : ℕ), (b / p ^ b.factorization p : ℕ), ?_, ?_⟩
  · intro h
    apply Nat.not_dvd_ordCompl hp hb
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  · have ha' : (a : ℚ) = (p : ℚ) ^ a.factorization p *
        ((a / p ^ a.factorization p : ℕ) : ℚ) := by
      have hnat := Nat.ordProj_mul_ordCompl_eq_self a p
      have := congrArg (fun m : ℕ => (m : ℚ)) hnat
      push_cast at this
      rw [← this]
    have hb'' : (b : ℚ) = (p : ℚ) ^ b.factorization p *
        ((b / p ^ b.factorization p : ℕ) : ℚ) := by
      have hnat := Nat.ordProj_mul_ordCompl_eq_self b p
      have := congrArg (fun m : ℕ => (m : ℚ)) hnat
      push_cast at this
      rw [← this]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hcompl : ((b / p ^ b.factorization p : ℕ) : ℚ) ≠ 0 := by
      have : 0 < b / p ^ b.factorization p := Nat.ordCompl_pos p hb
      exact_mod_cast this.ne'
    rw [ha', hb'', zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    simp only [Int.cast_natCast]
    field_simp

/-- `p ∤ b`이면 `p^d ∣ b * z`에서 `p^d ∣ z`를 얻는다. -/
lemma prime_pow_dvd_of_mul_not_dvd (hp : p.Prime) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b)
    (d : ℕ) (z : ℤ) (h : (p : ℤ) ^ d ∣ b * z) : (p : ℤ) ^ d ∣ z := by
  have hprime : Prime (p : ℤ) := by
    rw [← Nat.prime_iff_prime_int]; exact hp
  induction d generalizing z with
  | zero => simp
  | succ d ih =>
    have hp_dvd : (p : ℤ) ∣ b * z :=
      dvd_trans ⟨(p : ℤ) ^ d, by ring⟩ h
    have hpz : (p : ℤ) ∣ z := by
      rcases (hprime.dvd_mul.mp hp_dvd) with h' | h'
      · exact absurd h' hb
      · exact h'
    obtain ⟨z', rfl⟩ := hpz
    have hdvd' : (p : ℤ) ^ d ∣ b * z' := by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      apply mul_left_cancel₀ hp0
      calc (p : ℤ) * (b * z') = b * ((p : ℤ) * z') := by ring
        _ = (p : ℤ) ^ (d + 1) * c := hc
        _ = (p : ℤ) * ((p : ℤ) ^ d * c) := by ring
    obtain ⟨c, hc⟩ := ih z' hdvd'
    exact ⟨c, by rw [hc, pow_succ']; ring⟩

/-- valuation이 `d` 이상인 정수는 `p^d`로 나눠진다. -/
lemma pow_dvd_of_vpGe_int (hp : p.Prime) {d : ℕ} {z : ℤ} (hz : VpGe p d (z : ℚ)) :
    (p : ℤ) ^ d ∣ z := by
  obtain ⟨a, b, hb, h⟩ := hz
  have hb0 : (b : ℚ) ≠ 0 := by
    rintro h0; apply hb; simp [Int.cast_eq_zero.mp h0]
  have hmul : b * z = (p : ℤ) ^ d * a := by
    have h' : (b : ℚ) * z = (p : ℚ) ^ d * a := by
      rw [h, zpow_natCast]; field_simp
    exact_mod_cast h'
  exact prime_pow_dvd_of_mul_not_dvd hp hb d z ⟨a, hmul⟩

/-- `F(N)`의 `k`번째 항: `ε^k * (N+2k)/N * C(N+k-1,k)^m`. -/
def term (ε : ℤ) (m N k : ℕ) : ℚ :=
  (ε : ℚ) ^ k * ((N + 2 * k : ℕ) : ℚ) / N * (Nat.choose (N + k - 1) k : ℚ) ^ m

/-- `F(N) = (1/N) Σ_{k=0}^{KN} ε^k (N+2k) C(N+k-1,k)^m`. -/
def F (K : ℕ) (ε : ℤ) (m N : ℕ) : ℚ :=
  ∑ k ∈ range (K * N + 1), term ε m N k

lemma F_eq (K : ℕ) (ε : ℤ) (m N : ℕ) :
    F K ε m N = (1 / N) * ∑ k ∈ range (K * N + 1),
      (ε : ℚ) ^ k * (N + 2 * k : ℕ) * (Nat.choose (N + k - 1) k : ℚ) ^ m := by
  rw [F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [term]
  push_cast
  ring

/-- 항의 정수 표현: `(N+2k)/N * C^m = (C + 2C') * C^(m-1)`
(단, `C = C(N+k-1,k)`, `C' = C(N+k-1,k-1)`). -/
def termInt (ε : ℤ) (m N k : ℕ) : ℤ :=
  if k = 0 then 1
  else ε ^ k * (Nat.choose (N + k - 1) k + 2 * Nat.choose (N + k - 1) (k - 1)) *
    (Nat.choose (N + k - 1) k : ℤ) ^ (m - 1)

/-- 핵심 항등식 `k * C(N+k-1,k) = N * C(N+k-1,k-1)`. -/
lemma choose_key (N k : ℕ) (hN : 0 < N) (hk : 0 < k) :
    k * Nat.choose (N + k - 1) k = N * Nat.choose (N + k - 1) (k - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := Nat.choose_succ_right_eq (N + k + 1) k
  have e1 : N + 1 + (k + 1) - 1 = N + k + 1 := by omega
  rw [e1]
  simp only [Nat.add_sub_cancel]
  rw [Nat.mul_comm (k + 1), h, show N + k + 1 - k = N + 1 by omega]
  ring

lemma term_eq_termInt {ε : ℤ} {m N k : ℕ} (hm : 1 ≤ m) (hN : 0 < N) :
    term ε m N k = (termInt ε m N k : ℚ) := by
  by_cases hk : k = 0
  · subst hk
    rw [term, termInt]
    simp [hN.ne']
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [term, termInt]
    simp only [hk, ↓reduceIte, Nat.add_sub_cancel]
    set C := Nat.choose (N + k - 1) k with hC
    set C' := Nat.choose (N + k - 1) (k - 1) with hC'
    have key : (k : ℚ) * C = N * C' := by
      have := choose_key N k hN hk'
      exact_mod_cast this
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have hk'' : (k : ℚ) ≠ 0 := by exact_mod_cast hk'.ne'
    have hfactor : ((N + 2 * k : ℕ) : ℚ) / N * (C : ℚ) = C + 2 * C' := by
      field_simp
      push_cast
      linarith [key]
    calc (ε : ℚ) ^ k * ((N + 2 * k : ℕ) : ℚ) / N * (C : ℚ) ^ (m + 1)
        = (ε : ℚ) ^ k * (((N + 2 * k : ℕ) : ℚ) / N * C) * (C : ℚ) ^ m := by
          rw [pow_succ]; ring
      _ = ((ε ^ k * (C + 2 * C') * (C : ℤ) ^ m : ℤ) : ℚ) := by
          rw [hfactor]; push_cast; ring

/-- `F`의 정수값. -/
def Fint (K : ℕ) (ε : ℤ) (m N : ℕ) : ℤ :=
  ∑ k ∈ range (K * N + 1), termInt ε m N k

lemma F_eq_Fint {K : ℕ} {ε : ℤ} {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) :
    F K ε m N = (Fint K ε m N : ℚ) := by
  rw [F, Fint, Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ => term_eq_termInt hm hN

/-- Jacobsthal 합동식 (비율형): `p ≥ 5`인 소수, `a > b > 0`이면
`v_p(C(pa,pb)/C(a,b) - 1) ≥ 3 + v_p(ab(a-b))`. -/
def Jacobsthal (p : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < b → b < a →
    VpGe p (3 + ((a * b * (a - b)).factorization p : ℤ))
      ((Nat.choose (p * a) (p * b) : ℚ) / Nat.choose a b - 1)

/-- `t * Y = A * C'`이면 `v_p(Y) ≥ max(0, v_p(A) - v_p(t))`. -/
lemma vpGe_of_mul_eq (hp : p.Prime) {A t Y C' : ℕ} (ht : 0 < t)
    (h : t * Y = A * C') :
    VpGe p (max 0 ((A.factorization p : ℤ) - t.factorization p)) (Y : ℚ) := by
  have hY : (Y : ℚ) = (A : ℚ) / t * C' := by
    have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    have h' : (t : ℚ) * Y = A * C' := by exact_mod_cast h
    linarith [h']
  have h1 : VpGe p ((A.factorization p : ℤ) - t.factorization p) (Y : ℚ) := by
    rw [hY]
    simpa using (vpGe_natCast_div hp ht.ne').mul_nat hp C'
  have h0 : VpGe p 0 (Y : ℚ) := vpGe_of_nat hp Y
  by_cases hle : 0 ≤ (A.factorization p : ℤ) - t.factorization p
  · rw [max_eq_right hle]; exact h1
  · rw [max_eq_left (le_of_not_ge hle)]; exact h0

/-- `p ∤ k`, `k ≥ 1`인 항은 `p^(3r)`로 나눠진다 (`m ≥ 4`, `v_p(N) ≥ r`). -/
lemma vpGe_term_of_not_dvd (hp : p.Prime) {ε : ℤ} {m N k r : ℕ}
    (hm : 4 ≤ m) (hN : 0 < N) (hk : 0 < k) (hpk : ¬ p ∣ k)
    (hr : r ≤ N.factorization p) :
    VpGe p (3 * r) (term ε m N k) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set C := Nat.choose (N + k - 1) k with hC
  set C' := Nat.choose (N + k - 1) (k - 1) with hC'
  have key : k * C = N * C' := choose_key N k hN hk
  have hCval : VpGe p (N.factorization p) (C : ℚ) := by
    have hkfact : k.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpk
    have := vpGe_of_mul_eq hp hk key
    rw [hkfact] at this
    simpa using this
  have hterm : term ε (m + 1) N k =
      ((ε : ℚ) ^ k * (N + 2 * k : ℕ) * ((C' : ℚ) / k)) * (C : ℚ) ^ m := by
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have key' : (k : ℚ) * C = N * C' := by exact_mod_cast key
    have hCN : (C : ℚ) / N = C' / k := by
      field_simp
      ring_nf at key' ⊢
      linarith [key']
    rw [term, pow_succ, ← hCN]
    push_cast
    ring
  rw [hterm]
  have hpow : VpGe p (m * (N.factorization p : ℤ)) ((C : ℚ) ^ m) :=
    hCval.pow_nat hp m
  have hrest : VpGe p 0 ((ε : ℚ) ^ k * (N + 2 * k : ℕ) * ((C' : ℚ) / k)) := by
    have h1 : VpGe p 0 ((ε : ℚ) ^ k) := by
      have := (vpGe_of_int hp ε).pow_nat hp k
      simpa using this
    have h2 : VpGe p 0 ((C' : ℚ) / k) :=
      (vpGe_of_nat hp C').div_nat_of_not_dvd hp hpk
    have := (h1.mul_nat hp (N + 2 * k)).mul hp h2
    simpa using this
  have hprod := hrest.mul hp hpow
  apply hprod.mono hp
  have hm' : 3 ≤ m := by omega
  have hs : (r : ℤ) ≤ N.factorization p := by exact_mod_cast hr
  have hs0 : (0 : ℤ) ≤ N.factorization p := by positivity
  nlinarith [hm', hs, hs0, sq_nonneg ((N.factorization p : ℤ) - r)]


/-- `p ∣ k`인 항과 아래 단계 항의 차이: `v_p ≥ 3 * v_p(A) + 3`
(Jacobsthal 가정 사용). -/
lemma vpGe_term_diff (hp : p.Prime) (hp5 : 5 ≤ p) (hJ : Jacobsthal p)
    {ε : ℤ} {m A t : ℕ} (hε : ε = 1 ∨ ε = -1) (hm : 4 ≤ m)
    (hA : 0 < A) (ht : 0 < t) :
    VpGe p (3 * (A.factorization p : ℤ) + 3)
      (term ε m (p * A) (p * t) - term ε m A t) := by
  set M := A + t with hM
  set X : ℚ := (Nat.choose (p * A + p * t - 1) (p * t) : ℚ) with hX
  set Y : ℚ := (Nat.choose (A + t - 1) t : ℚ) with hY
  set s : ℤ := (A.factorization p : ℤ) with hs
  set v : ℤ := (t.factorization p : ℤ) with hv
  set w : ℤ := max 0 (s - v) with hw
  have hMpos : 0 < M := by omega
  have htM : t < M := by omega
  -- 항의 인수분해
  have hεp : (ε : ℚ) ^ (p * t) = (ε : ℚ) ^ t := by
    rcases hε with rfl | rfl
    · simp
    · have hodd : Odd p := hp.odd_of_ne_two (by omega)
      rw [pow_mul]
      simp [hodd.neg_one_pow]
  have hterm1 : term ε m (p * A) (p * t) =
      (ε : ℚ) ^ t * (((A + 2 * t : ℕ) : ℚ) / A) * X ^ m := by
    rw [term, hεp, ← hX]
    have hpA : ((p * A : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero hp.pos.ne' hA.ne'
    have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    field_simp
    push_cast
    ring
  have hterm2 : term ε m A t =
      (ε : ℚ) ^ t * (((A + 2 * t : ℕ) : ℚ) / A) * Y ^ m := by
    rw [term, ← hY]; ring
  have hdiff : term ε m (p * A) (p * t) - term ε m A t =
      (ε : ℚ) ^ t * (((A + 2 * t : ℕ) : ℚ) / A) * ((X - Y) *
        ∑ i ∈ range m, X ^ i * Y ^ (m - 1 - i)) := by
    rw [hterm1, hterm2, (Commute.all X Y).mul_geom_sum₂ m]
    ring
  -- 가중치의 valuation
  have hweight : VpGe p (min 0 (v - s)) (((A + 2 * t : ℕ) : ℚ) / A) := by
    have heq : (((A + 2 * t : ℕ) : ℚ) / A) = 1 + 2 * ((t : ℚ) / A) := by
      have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
      field_simp
      push_cast
      ring
    rw [heq]
    have h1 : VpGe p 0 (1 : ℚ) := by simpa using vpGe_of_int hp 1
    have h2 : VpGe p (v - s) (2 * ((t : ℚ) / A)) := by
      have := vpGe_natCast_div hp (a := t) (b := A) hA.ne'
      have := this.mul_int hp 2
      convert this using 1; ring
    exact h1.add_min hp h2
  -- X, Y의 valuation
  have hYval : VpGe p w Y := by
    have key : t * Nat.choose (A + t - 1) t =
        A * Nat.choose (A + t - 1) (t - 1) := choose_key A t hA ht
    have := vpGe_of_mul_eq hp ht key
    exact this
  have hXval : VpGe p w X := by
    have key : t * Nat.choose (p * A + p * t - 1) (p * t) =
        A * Nat.choose (p * A + p * t - 1) (p * t - 1) := by
      have h := choose_key (p * A) (p * t)
        (Nat.mul_pos hp.pos hA) (Nat.mul_pos hp.pos ht)
      have h' : p * (t * Nat.choose (p * A + p * t - 1) (p * t)) =
          p * (A * Nat.choose (p * A + p * t - 1) (p * t - 1)) := by
        have e : p * A + p * t - 1 = p * A + p * t - 1 := rfl
        calc p * (t * Nat.choose (p * A + p * t - 1) (p * t))
            = (p * t) * Nat.choose (p * A + p * t - 1) (p * t) := by ring
          _ = (p * A) * Nat.choose (p * A + p * t - 1) (p * t - 1) := h
          _ = p * (A * Nat.choose (p * A + p * t - 1) (p * t - 1)) := by ring
      exact Nat.mul_left_cancel hp.pos h'
    have := vpGe_of_mul_eq hp ht key
    exact this
  -- X - Y = Y * (Jacobsthal 비율 - 1)
  have hXY : X - Y = Y * ((Nat.choose (p * M) (p * t) : ℚ) / Nat.choose M t - 1) := by
    have hYid : (M : ℚ) * Y = A * Nat.choose M t := by
      have h := Nat.choose_mul_succ_eq (M - 1) t
      rw [show M - 1 + 1 = M by omega, show M - t = A by omega] at h
      have h' : Nat.choose (M - 1) t * M = Nat.choose M t * A := h
      have hY' : Y = Nat.choose (M - 1) t := by rw [hY, hM]
      rw [hY']
      have := congrArg (fun n : ℕ => (n : ℚ)) h'
      push_cast at this
      linarith [this]
    have hXid : (M : ℚ) * X = A * Nat.choose (p * M) (p * t) := by
      have h := Nat.choose_mul_succ_eq (p * M - 1) (p * t)
      have e2 : p * M - p * t = p * A := by
        have hdist : p * M = p * A + p * t := by rw [hM]; ring
        omega
      rw [show p * M - 1 + 1 = p * M by
        have : 0 < p * M := Nat.mul_pos hp.pos hMpos; omega, e2] at h
      have hX' : X = Nat.choose (p * M - 1) (p * t) := by
        rw [hX, hM]; congr 1; ring
      have hnat : Nat.choose (p * M - 1) (p * t) * M =
          Nat.choose (p * M) (p * t) * A := by
        apply Nat.mul_left_cancel (n := p) hp.pos
        calc p * (Nat.choose (p * M - 1) (p * t) * M)
            = Nat.choose (p * M - 1) (p * t) * (p * M) := by ring
          _ = Nat.choose (p * M) (p * t) * (p * A) := h
          _ = p * (Nat.choose (p * M) (p * t) * A) := by ring
      rw [hX']
      have := congrArg (fun n : ℕ => (n : ℚ)) hnat
      push_cast at this
      linarith [this]
    have hC0 : (Nat.choose M t : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos htM.le).ne'
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hcross : (Nat.choose M t : ℚ) * X = Nat.choose (p * M) (p * t) * Y := by
      apply mul_left_cancel₀ hM'
      calc (M : ℚ) * ((Nat.choose M t : ℚ) * X)
          = Nat.choose M t * ((M : ℚ) * X) := by ring
        _ = Nat.choose (p * M) (p * t) * ((M : ℚ) * Y) := by
            rw [hXid, hYid]; ring
        _ = (M : ℚ) * (Nat.choose (p * M) (p * t) * Y) := by ring
    field_simp
    ring_nf at hcross ⊢
    linarith [hcross]
  have hJ' := hJ M t ht htM
  have hfact : (M.factorization p : ℤ) + v + s ≤
      ((M * t * (M - t)).factorization p : ℤ) := by
    have e : M - t = A := by omega
    rw [e]
    have h1 : (M * t * A).factorization p =
        M.factorization p + t.factorization p + A.factorization p := by
      rw [Nat.factorization_mul (Nat.mul_ne_zero hMpos.ne' ht.ne') hA.ne',
        Nat.factorization_mul hMpos.ne' ht.ne']
      simp [add_assoc]
    rw [h1, hs, hv]
    push_cast
    exact le_refl _
  have hMfact : min s v ≤ (M.factorization p : ℤ) := by
    by_cases hle : s ≤ v
    · rw [min_eq_left hle, hs]
      have hle' : A.factorization p ≤ t.factorization p := by
        rw [hs, hv] at hle; exact_mod_cast hle
      have hdvd : p ^ A.factorization p ∣ M := by
        have h1 : p ^ A.factorization p ∣ A := Nat.ordProj_dvd A p
        have h2 : p ^ A.factorization p ∣ t :=
          (hp.pow_dvd_iff_le_factorization ht.ne').mpr hle'
        have := dvd_add h1 h2
        rwa [hM]
      have := (hp.pow_dvd_iff_le_factorization hMpos.ne').mp hdvd
      exact_mod_cast this
    · have hle' : v ≤ s := le_of_not_ge hle
      rw [min_eq_right hle', hv]
      have hle'' : t.factorization p ≤ A.factorization p := by
        rw [hs, hv] at hle'; exact_mod_cast hle'
      have hdvd : p ^ t.factorization p ∣ M := by
        have h1 : p ^ t.factorization p ∣ t := Nat.ordProj_dvd t p
        have h2 : p ^ t.factorization p ∣ A :=
          (hp.pow_dvd_iff_le_factorization hA.ne').mpr hle''
        have := dvd_add h2 h1
        rwa [hM]
      have := (hp.pow_dvd_iff_le_factorization hMpos.ne').mp hdvd
      exact_mod_cast this
  have hXYval : VpGe p (w + (3 + (min s v + v + s))) (X - Y) := by
    rw [hXY]
    have hprod := hYval.mul hp hJ'
    apply hprod.mono hp
    have := hfact
    have := hMfact
    linarith
  -- 코인자
  have hco : VpGe p (((m - 1 : ℕ) : ℤ) * w)
      (∑ i ∈ range m, X ^ i * Y ^ (m - 1 - i)) := by
    apply vpGe_sum hp
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := hXval.pow_nat hp i
    have h2 := hYval.pow_nat hp (m - 1 - i)
    have hprod := h1.mul hp h2
    apply hprod.mono hp
    have hw0 : 0 ≤ w := le_max_left 0 _
    have hi' : i + (m - 1 - i) = m - 1 := by omega
    have : ((i : ℤ) * w + ((m - 1 - i : ℕ) : ℤ) * w) = ((m - 1 : ℕ) : ℤ) * w := by
      have : ((i : ℤ) + ((m - 1 - i : ℕ) : ℤ)) = ((m - 1 : ℕ) : ℤ) := by
        exact_mod_cast hi'
      calc (i : ℤ) * w + ((m - 1 - i : ℕ) : ℤ) * w
          = ((i : ℤ) + ((m - 1 - i : ℕ) : ℤ)) * w := by ring
        _ = ((m - 1 : ℕ) : ℤ) * w := by rw [this]
    exact le_of_eq this.symm
  -- 결합
  rw [hdiff]
  have hεval : VpGe p 0 ((ε : ℚ) ^ t) := by
    have := (vpGe_of_int hp ε).pow_nat hp t
    simpa using this
  have hprod := (hεval.mul hp hweight).mul hp (hXYval.mul hp hco)
  apply hprod.mono hp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  by_cases hcase : v < s
  · have hw' : w = s - v := by rw [hw, max_eq_right (by linarith)]
    have hmin1 : min 0 (v - s) = v - s := min_eq_right (by linarith)
    have hmin2 : min s v = v := min_eq_right hcase.le
    rw [hw', hmin1, hmin2]
    have hm1 : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hm1]
    nlinarith [hm', hcase, hs0, hv0,
      mul_nonneg (show (0 : ℤ) ≤ (m : ℤ) - 3 by linarith)
        (show (0 : ℤ) ≤ s - v by linarith)]
  · have hcase' : s ≤ v := le_of_not_gt hcase
    have hw' : w = 0 := by rw [hw, max_eq_left (by linarith)]
    have hmin1 : min 0 (v - s) = 0 := min_eq_left (by linarith)
    have hmin2 : min s v = s := min_eq_left hcase'
    rw [hw', hmin1, hmin2]
    simp
    linarith


/-- 본 정리 (Jacobsthal 가정 아래): `K ≥ 1`, `ε = ±1`, `m ≥ 4`,
소수 `p ≥ 5`, `n, r ≥ 1`이면 `F(np^r) - F(np^(r-1))`는 정수이고
`p^(3r)`로 나눠진다. -/
theorem main_of_jacobsthal (hp : p.Prime) (hp5 : 5 ≤ p) (hJ : Jacobsthal p)
    {K : ℕ} {ε : ℤ} {m n r : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hm : 4 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ z : ℤ, F K ε m (n * p ^ r) - F K ε m (n * p ^ (r - 1)) = (z : ℚ) ∧
      (p : ℤ) ^ (3 * r) ∣ z := by
  set A := n * p ^ (r - 1) with hA
  have hApos : 0 < A := Nat.mul_pos (by omega) (pow_pos hp.pos _)
  have hN : n * p ^ r = p * A := by
    rw [hA]
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp [pow_succ]
    ring
  have hsA : r - 1 ≤ A.factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hApos.ne').mp
    rw [hA]
    exact ⟨n, by ring⟩
  have hsN : r ≤ (p * A).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hp.pos hApos).ne').mp
    rw [hA]
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact ⟨n, by rw [pow_succ]; ring⟩
  -- 합의 분리
  have hsplit : F K ε m (p * A) - F K ε m A =
      (∑ k ∈ (range (K * (p * A) + 1)).filter (fun k => ¬ p ∣ k), term ε m (p * A) k) +
      ∑ t ∈ range (K * A + 1), (term ε m (p * A) (p * t) - term ε m A t) := by
    have hfilter : (range (K * (p * A) + 1)).filter (fun k => p ∣ k) =
        (range (K * A + 1)).image (fun t => p * t) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, t, rfl⟩
        refine ⟨t, ?_, rfl⟩
        have : p * t ≤ K * (p * A) := by omega
        have hple : p * t ≤ p * (K * A) := by
          calc p * t ≤ K * (p * A) := this
            _ = p * (K * A) := by ring
        have := Nat.le_of_mul_le_mul_left hple hp.pos
        omega
      · rintro ⟨t, ht, rfl⟩
        constructor
        · have : t ≤ K * A := by omega
          calc p * t ≤ p * (K * A) := Nat.mul_le_mul_left p this
            _ = K * (p * A) := by ring
            _ < K * (p * A) + 1 := by omega
        · exact Dvd.intro t rfl
    have hsum : ∑ k ∈ range (K * (p * A) + 1), term ε m (p * A) k =
        (∑ k ∈ (range (K * (p * A) + 1)).filter (fun k => ¬ p ∣ k),
          term ε m (p * A) k) +
        ∑ t ∈ range (K * A + 1), term ε m (p * A) (p * t) := by
      rw [← Finset.sum_filter_add_sum_filter_not (range (K * (p * A) + 1))
        (fun k => p ∣ k) (term ε m (p * A))]
      rw [hfilter, Finset.sum_image]
      · ring
      · intro x _ y _ hxy
        exact Nat.mul_left_cancel hp.pos hxy
    rw [F, F, hsum, Finset.sum_sub_distrib]
    ring
  have hval : VpGe p (3 * r) (F K ε m (p * A) - F K ε m A) := by
    rw [hsplit]
    apply VpGe.add hp
    · apply vpGe_sum hp
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · exact absurd (dvd_zero p) hk.2
        · exact h
      exact vpGe_term_of_not_dvd hp hm (Nat.mul_pos hp.pos hApos) hkpos hk.2 hsN
    · apply vpGe_sum hp
      intro t _
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · have : term ε m (p * A) (p * 0) - term ε m A 0 = 0 := by
          have hpA : ((p * A : ℕ) : ℚ) ≠ 0 := by
            exact_mod_cast Nat.mul_ne_zero hp.pos.ne' hApos.ne'
          simp [term, hApos.ne', show (p : ℚ) * A ≠ 0 by positivity]
        rw [this]
        exact vpGe_zero hp _
      · have h := vpGe_term_diff hp hp5 hJ hε hm hApos ht
        apply h.mono hp
        have hsA' : ((r : ℤ) - 1) ≤ A.factorization p := by
          have : r - 1 ≤ A.factorization p := hsA
          omega
        linarith
  refine ⟨Fint K ε m (n * p ^ r) - Fint K ε m (n * p ^ (r - 1)), ?_, ?_⟩
  · rw [F_eq_Fint (by omega) (Nat.mul_pos (by omega) (pow_pos hp.pos _)),
      F_eq_Fint (by omega) (Nat.mul_pos (by omega) (pow_pos hp.pos _))]
    push_cast
    ring
  · apply pow_dvd_of_vpGe_int hp
    have hval' : VpGe p (3 * r)
        ((Fint K ε m (n * p ^ r) - Fint K ε m (n * p ^ (r - 1)) : ℤ) : ℚ) := by
      push_cast
      rw [← F_eq_Fint (by omega) (Nat.mul_pos (by omega) (pow_pos hp.pos _)),
        ← F_eq_Fint (by omega) (Nat.mul_pos (by omega) (pow_pos hp.pos _)),
        hN, ← hA]
      exact hval
    simpa using hval'

/-- `F`의 정수성과 합동식을 분리한 형태. -/
theorem main_of_jacobsthal' (hp : p.Prime) (hp5 : 5 ≤ p) (hJ : Jacobsthal p)
    {K : ℕ} {ε : ℤ} {m n r : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hm : 4 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (∃ z : ℤ, F K ε m (n * p ^ r) = z) ∧
    (∃ z : ℤ, F K ε m (n * p ^ (r - 1)) = z) ∧
    VpGe p (3 * r) (F K ε m (n * p ^ r) - F K ε m (n * p ^ (r - 1))) := by
  obtain ⟨z, hz, hdvd⟩ := main_of_jacobsthal hp hp5 hJ hε hm hn hr
  refine ⟨⟨Fint K ε m (n * p ^ r), F_eq_Fint (by omega)
      (Nat.mul_pos (by omega) (pow_pos hp.pos _))⟩,
    ⟨Fint K ε m (n * p ^ (r - 1)), F_eq_Fint (by omega)
      (Nat.mul_pos (by omega) (pow_pos hp.pos _))⟩, ?_⟩
  rw [hz]
  obtain ⟨c, rfl⟩ := hdvd
  have : VpGe p (3 * r) (((p : ℤ) ^ (3 * r) * c : ℤ) : ℚ) := by
    have h1 : VpGe p ((3 * r : ℕ) : ℤ) (((p : ℤ) ^ (3 * r) : ℤ) : ℚ) := by
      refine ⟨1, 1, ?_, ?_⟩
      · intro h; exact hp.not_dvd_one (by exact_mod_cast h)
      · simp only [Int.cast_pow, Int.cast_natCast, Int.cast_one, div_one,
          zpow_natCast, mul_one]
    have h2 := h1.mul_int hp c
    convert h2 using 1
    · push_cast; ring
    · push_cast; ring
  exact this

/-! ## Jacobsthal 합동식 증명

고전 증명을 대칭 곱 형태로 정리한다. `c = a - b`로 두면
`C(pa,pb)/C(a,b) = ∏_{u=1}^{p-1}∏_{m=0}^{b-1} (1 + pc/(u+pm))`이고,
`(u,m) ↔ (p-u, b-1-m)`로 짝지으면
`= ∏_{u=1}^{(p-1)/2}∏_{m=0}^{b-1} (1 + p²ac / ((u+pm)(pb-u-pm)))`가 된다.
오른쪽 곱을 전개한 계수 `τ_k`는 Newton 항등식과 거듭제곱합
`s_j = Σ ((u+pm)(pb-u-pm))^{-j}`의 추정
(`v_p(s_1) ≥ 1+v_p(b)`, `j ≥ 2`이면 `v_p(s_j) ≥ v_p(b)`)으로 bound한다.
거듭제곱합 추정은 `v_p(b)`에 대한 귀납으로 얻는다. -/

section JacobsthalProof

lemma VpGe.div_int_of_not_dvd (hp : p.Prime) {t : ℤ} {x : ℚ} (hx : VpGe p t x)
    {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : VpGe p t (x / n) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  refine ⟨a, b * n, ?_, ?_⟩
  · intro h
    have hprime : Prime (p : ℤ) := by
      rw [← Nat.prime_iff_prime_int]; exact hp
    rcases (hprime.dvd_mul.mp h) with h | h
    · exact hb h
    · exact hn h
  · push_cast
    ring

lemma vpGe_int_div_of_not_dvd (hp : p.Prime) (a : ℤ) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    VpGe p 0 ((a : ℚ) / b) :=
  (vpGe_of_int hp a).div_int_of_not_dvd hp hb

lemma vpGe_prod (hp : p.Prime) {ι : Type*} (s : Finset ι) {t : ℤ} {f : ι → ℚ}
    (hf : ∀ i ∈ s, VpGe p t (f i)) : VpGe p (s.card * t) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using vpGe_of_int hp 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := (hf a (Finset.mem_insert_self a s)).mul hp
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h using 1
    push_cast
    ring

/-- 분자가 `p^k`로 나눠지고 분모가 단위인 정수 비. -/
lemma vpGe_of_dvd_int_div (hp : p.Prime) {k : ℕ} {a b : ℤ}
    (ha : (p : ℤ) ^ k ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    VpGe p k ((a : ℚ) / b) := by
  obtain ⟨c, rfl⟩ := ha
  have h1 : VpGe p (k : ℤ) (((p : ℤ) ^ k : ℤ) : ℚ) := by
    refine ⟨1, 1, ?_, ?_⟩
    · intro h; exact hp.not_dvd_one (by exact_mod_cast h)
    · simp
  have h2 := (h1.mul_int hp c).div_int_of_not_dvd hp hb
  convert h2 using 1
  push_cast
  ring

/-- 공통분모로 본 차이의 valuation. -/
lemma vpGe_sub_int_div (hp : p.Prime) {k : ℕ} {a b c d : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hd : ¬ (p : ℤ) ∣ d)
    (h : (p : ℤ) ^ k ∣ a * d - c * b) :
    VpGe p k ((a : ℚ) / b - c / d) := by
  have hb0 : (b : ℚ) ≠ 0 := by
    rintro h0; apply hb; simp [Int.cast_eq_zero.mp h0]
  have hd0 : (d : ℚ) ≠ 0 := by
    rintro h0; apply hd; simp [Int.cast_eq_zero.mp h0]
  have hbd : ¬ (p : ℤ) ∣ b * d := by
    intro h'
    have hprime : Prime (p : ℤ) := by
      rw [← Nat.prime_iff_prime_int]; exact hp
    rcases (hprime.dvd_mul.mp h') with h' | h'
    · exact hb h'
    · exact hd h'
  have heq : (a : ℚ) / b - c / d = ((a * d - c * b : ℤ) : ℚ) / (b * d) := by
    field_simp
    push_cast
    ring
  rw [heq]
  convert vpGe_of_dvd_int_div hp h hbd using 1
  push_cast
  ring

/-- 단위 분모의 역수 거듭제곱 차이. -/
lemma vpGe_one_div_pow_sub (hp : p.Prime) {k j : ℕ} {X Y : ℤ}
    (hX : ¬ (p : ℤ) ∣ X) (hY : ¬ (p : ℤ) ∣ Y)
    (h : (p : ℤ) ^ k ∣ X - Y) :
    VpGe p k (1 / (X : ℚ) ^ j - 1 / (Y : ℚ) ^ j) := by
  have hprime : Prime (p : ℤ) := by
    rw [← Nat.prime_iff_prime_int]; exact hp
  have hXj : ¬ (p : ℤ) ∣ X ^ j := fun hdvd => hX (hprime.dvd_of_dvd_pow hdvd)
  have hYj : ¬ (p : ℤ) ∣ Y ^ j := fun hdvd => hY (hprime.dvd_of_dvd_pow hdvd)
  have hdvd : (p : ℤ) ^ k ∣ (1 : ℤ) * Y ^ j - 1 * X ^ j := by
    have h1 : X - Y ∣ Y ^ j - X ^ j := by
      have := sub_dvd_pow_sub_pow Y X j
      obtain ⟨c, hc⟩ := this
      exact ⟨-c, by rw [hc]; ring⟩
    simpa using dvd_trans h h1
  have h2 := vpGe_sub_int_div hp hXj hYj hdvd
  convert h2 using 1
  push_cast
  ring

lemma VpGe.div_nat_factorization (hp : p.Prime) {t : ℤ} {x : ℚ} (hx : VpGe p t x)
    {k : ℕ} (hk : 0 < k) :
    VpGe p (t - k.factorization p) (x / k) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  set v := k.factorization p with hv
  have hk' : k = p ^ v * (k / p ^ v) := (Nat.ordProj_mul_ordCompl_eq_self k p).symm
  have hunit : ¬ p ∣ k / p ^ v := Nat.not_dvd_ordCompl hp hk.ne'
  refine ⟨a, b * ((k / p ^ v : ℕ) : ℤ), ?_, ?_⟩
  · intro h
    have hprime : Prime (p : ℤ) := by
      rw [← Nat.prime_iff_prime_int]; exact hp
    rcases (hprime.dvd_mul.mp h) with h | h
    · exact hb h
    · apply hunit
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have hcompl : ((k / p ^ v : ℕ) : ℚ) ≠ 0 := by
      have : 0 < k / p ^ v := Nat.ordCompl_pos p hk.ne'
      exact_mod_cast this.ne'
    rw [zpow_sub₀ hp0, zpow_natCast]
    have hk'' : (k : ℚ) = (p : ℚ) ^ v * ((k / p ^ v : ℕ) : ℚ) := by
      have hcast := congrArg (fun m : ℕ => (m : ℚ)) hk'
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    rw [hk'']
    field_simp
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp

lemma natCast_zmod_ne_zero_of_lt (hp : p.Prime) {a : ℕ} (ha : 0 < a) (hlt : a < p) :
    ((a : ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h
  exact absurd (Nat.le_of_dvd ha hdvd) (not_le.mpr hlt)

lemma not_dvd_int_of_zmod_ne_zero {x : ℤ} (h : (x : ZMod p) ≠ 0) :
    ¬ (p : ℤ) ∣ x := by
  intro hdvd
  apply h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hdvd


/-- `6 * Σ_{i<n} i² = 2n³ - 3n² + n` (정수형). -/
lemma six_mul_sum_range_sq (n : ℕ) :
    6 * ((∑ i ∈ range n, i ^ 2 : ℕ) : ℤ) = 2 * n ^ 3 - 3 * n ^ 2 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    push_cast at ih
    linarith [ih]


/-- `ZMod p` 위의 합을 `range p` 합으로. -/
lemma sum_zmod_eq_sum_range [NeZero p] (f : ZMod p → ZMod p) :
    (∑ x : ZMod p, f x) = ∑ i ∈ range p, f ((i : ℕ) : ZMod p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := NeZero.pos p; omega⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => f ((i : ℕ) : ZMod (q + 1))) (q + 1)]
  apply Fintype.sum_equiv (ZMod.finEquiv (q + 1)).symm.toEquiv
  intro x
  have hval : ((ZMod.finEquiv (q + 1)).symm x).val = x.val := by
    have h := (ZMod.finEquiv (q + 1)).apply_symm_apply x
    have hcast : (ZMod.finEquiv (q + 1)) ((ZMod.finEquiv (q + 1)).symm x) =
        (((ZMod.finEquiv (q + 1)).symm x).val : ZMod (q + 1)) := by
      exact (Fin.cast_val_eq_self _).symm
    rw [hcast] at h
    have h2 : (((ZMod.finEquiv (q + 1)).symm x).val : ZMod (q + 1)) = (x.val : ZMod (q + 1)) := by
      rw [h, ZMod.natCast_val, ZMod.cast_id]
    have hlt1 := ((ZMod.finEquiv (q + 1)).symm x).isLt
    have hlt2 := ZMod.val_lt x
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ (q + 1)).mp h2
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  simp [hval, ZMod.natCast_val, ZMod.cast_id]

/-- `Σ_{x ∈ ZMod p} x² = 0` (`p ≥ 5`). -/
lemma sum_zmod_sq_eq_zero [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ x : ZMod p, x ^ 2) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsum : (∑ x : ZMod p, x ^ 2) =
      ((∑ i ∈ range p, i ^ 2 : ℕ) : ZMod p) := by
    rw [sum_zmod_eq_sum_range, Nat.cast_sum]
    simp only [Nat.cast_pow]
  have h6 : (6 : ZMod p) * ((∑ i ∈ range p, i ^ 2 : ℕ) : ZMod p) = 0 := by
    have h := six_mul_sum_range_sq p
    have hcast := congrArg (fun z : ℤ => (z : ZMod p)) h
    push_cast at hcast
    rw [ZMod.natCast_self] at hcast
    simpa using hcast
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by exact_mod_cast h)
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have : p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl
    · norm_num at hdvd
    · exact (by decide : ¬ Nat.Prime 6) hp
  rw [hsum]
  exact (mul_eq_zero.mp h6).resolve_left h6ne

/-- 반쪽 역제곱합 `Σ_{u=1}^{(p-1)/2} 1/u²`의 valuation은 1 이상. -/
lemma vpGe_half_inv_sq (hp : p.Prime) (hp5 : 5 ≤ p) :
    VpGe p 1 (∑ u ∈ range ((p - 1) / 2), 1 / ((u + 1 : ℕ) : ℚ) ^ 2) := by
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ : ∃ n, p = 2 * n + 1 := by
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨n, hn⟩ := hodd
    exact ⟨n, by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hhalf : (p - 1) / 2 = n := by omega
  rw [hhalf]
  -- ZMod p에서의 반쪽 합 소멸
  have hS : (∑ u ∈ range n, (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹) = 0 := by
    have h2S : 2 * (∑ u ∈ range n, (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹) = 0 := by
      have hfull : (∑ u ∈ range (p - 1), (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹) = 0 := by
        have h1 : (∑ u ∈ range (p - 1), (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹) =
            ∑ x : ZMod p, (x ^ 2)⁻¹ := by
          have h := Finset.sum_range_succ' (fun i => (((i : ℕ) : ZMod p) ^ 2)⁻¹) (p - 1)
          rw [Nat.sub_add_cancel hp.pos] at h
          rw [sum_zmod_eq_sum_range, h]
          simp
        rw [h1]
        have h2 : (∑ x : ZMod p, (x ^ 2)⁻¹) = ∑ x : ZMod p, x ^ 2 := by
          refine Fintype.sum_equiv
            (Function.Involutive.toPerm Inv.inv (fun a => inv_inv a)) _ _ ?_
          intro x
          show (x ^ 2)⁻¹ = (x⁻¹) ^ 2
          rw [inv_pow]
        rw [h2]
        exact sum_zmod_sq_eq_zero hp hp5
      have hsplit : (∑ u ∈ range (p - 1), (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹) =
          2 * ∑ u ∈ range n, (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
        have hpp : p - 1 = n + n := by omega
        rw [hpp, Finset.sum_range_add]
        have hupper : (∑ u ∈ range n, (((n + u + 1 : ℕ) : ZMod p) ^ 2)⁻¹) =
            ∑ u ∈ range n, (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
          rw [← Finset.sum_range_reflect (fun u => (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹) n]
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mem_range] at hu
          have hcast : (((n + u + 1 : ℕ) : ZMod p)) =
              -(((n - 1 - u + 1 : ℕ) : ZMod p)) := by
            have heq : (n + u + 1) + (n - 1 - u + 1) = p := by omega
            have := congrArg (fun m : ℕ => ((m : ℕ) : ZMod p)) heq
            rw [ZMod.natCast_self] at this
            push_cast at this
            simp only [Nat.cast_add, Nat.cast_one]
            linear_combination this
          rw [hcast, neg_sq]
        rw [hupper]
        ring
      rw [← hsplit]
      exact hfull
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    exact (mul_eq_zero.mp h2S).resolve_left h2ne
  -- 공통분모 (n!)²
  set D := n.factorial with hD
  set A : ℕ := ∑ u ∈ range n, (D / (u + 1)) ^ 2 with hA
  have hDpos : 0 < D := Nat.factorial_pos n
  have hsum_eq : (∑ u ∈ range n, 1 / ((u + 1 : ℕ) : ℚ) ^ 2) =
      (A : ℚ) / (D : ℚ) ^ 2 := by
    rw [hA, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_range] at hu
    have hdvd : (u + 1) ∣ D := Nat.dvd_factorial (by omega) (by omega)
    have hD' : D = (D / (u + 1)) * (u + 1) := (Nat.div_mul_cancel hdvd).symm
    have hu0 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hcast : (D : ℚ) = (D / (u + 1) : ℕ) * (u + 1 : ℕ) := by
      have := congrArg (fun m : ℕ => (m : ℚ)) hD'
      simpa only [Nat.cast_mul] using this
    have hx0 : ((D / (u + 1) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < D / (u + 1) := Nat.div_pos (Nat.le_of_dvd hDpos hdvd) (by omega)
      exact_mod_cast this.ne'
    rw [hcast]
    field_simp
    push_cast
    ring
  have hpA : p ∣ A := by
    have hcast : ((A : ℕ) : ZMod p) = 0 := by
      rw [hA, Nat.cast_sum]
      have hterm : ∀ u ∈ range n,
          (((D / (u + 1)) ^ 2 : ℕ) : ZMod p) =
            (D : ZMod p) ^ 2 * (((u + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
        intro u hu
        rw [Finset.mem_range] at hu
        have hdvd : (u + 1) ∣ D := Nat.dvd_factorial (by omega) (by omega)
        have hD' : D = (D / (u + 1)) * (u + 1) := (Nat.div_mul_cancel hdvd).symm
        have hu0 : (((u + 1 : ℕ)) : ZMod p) ≠ 0 :=
          natCast_zmod_ne_zero_of_lt hp (by omega) (by omega)
        have hcast : (D : ZMod p) = ((D / (u + 1) : ℕ) : ZMod p) * ((u + 1 : ℕ) : ZMod p) := by
          have := congrArg (fun m : ℕ => ((m : ℕ) : ZMod p)) hD'
          simpa only [Nat.cast_mul] using this
        rw [Nat.cast_pow, hcast, mul_pow, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hu0), mul_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hS, mul_zero]
    exact (ZMod.natCast_eq_zero_iff A p).mp hcast
  have hpD : ¬ (p : ℤ) ∣ (D : ℤ) ^ 2 := by
    intro hdvd
    have hprime : Prime (p : ℤ) := by
      rw [← Nat.prime_iff_prime_int]; exact hp
    have hdvd' := hprime.dvd_of_dvd_pow hdvd
    have : p ∣ D := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd')
    rw [hD] at this
    have := (Nat.Prime.dvd_factorial hp).mp this
    omega
  rw [hsum_eq]
  have h := vpGe_of_dvd_int_div hp (k := 1) (a := (A : ℤ)) (b := (D : ℤ) ^ 2)
    (by simpa using Int.natCast_dvd_natCast.mpr hpA) hpD
  convert h using 1
  push_cast
  ring



/-- 짝지은 항의 분모 `(u+1+pm)(p(b-m)-(u+1))` (`u < (p-1)/2`, `m < b`). -/
def pairDenom (p b u m : ℕ) : ℤ :=
  ((u + 1 : ℤ) + p * m) * (p * ((b : ℤ) - m) - (u + 1))

def pairW (p b u m : ℕ) : ℚ := 1 / (pairDenom p b u m : ℚ)

/-- 거듭제곱합 `s_j(b) = Σ_{u,m} pairW^j`. -/
def pairSum (p b j : ℕ) : ℚ :=
  ∑ u ∈ range ((p - 1) / 2), ∑ m ∈ range b, (pairW p b u m) ^ j

lemma pairDenom_not_dvd (hp : p.Prime) (hp5 : 5 ≤ p) {b u m : ℕ}
    (hu : u < (p - 1) / 2) : ¬ (p : ℤ) ∣ pairDenom p b u m := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply not_dvd_int_of_zmod_ne_zero
  have hu1 : u + 1 < p := by omega
  have hne : (((u + 1 : ℕ)) : ZMod p) ≠ 0 :=
    natCast_zmod_ne_zero_of_lt hp (by omega) hu1
  have hcast : ((pairDenom p b u m : ℤ) : ZMod p) =
      -(((u + 1 : ℕ)) : ZMod p) ^ 2 := by
    simp only [pairDenom]
    push_cast
    rw [ZMod.natCast_self]
    ring
  rw [hcast]
  exact fun h => pow_ne_zero 2 hne (neg_eq_zero.mp h)

lemma pairDenom_ne_zero (hp : p.Prime) (hp5 : 5 ≤ p) {b u m : ℕ}
    (hu : u < (p - 1) / 2) : pairDenom p b u m ≠ 0 := by
  intro h
  exact pairDenom_not_dvd hp hp5 hu (h ▸ dvd_zero _)

lemma vpGe_pairW_pow (hp : p.Prime) (hp5 : 5 ≤ p) {b u m j : ℕ}
    (hu : u < (p - 1) / 2) : VpGe p 0 ((pairW p b u m) ^ j) := by
  have h : VpGe p 0 (pairW p b u m) := by
    have h2 := vpGe_int_div_of_not_dvd hp 1 (b := pairDenom p b u m)
      (pairDenom_not_dvd hp hp5 (b := b) (m := m) hu)
    simpa [pairW] using h2
  have h3 := h.pow_nat hp j
  simpa using h3

lemma sum_range_mul_eq (f : ℕ → ℚ) (b1 k : ℕ) :
    (∑ m ∈ range (k * b1), f m) =
      ∑ m0 ∈ range b1, ∑ s ∈ range k, f (m0 + b1 * s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (k + 1) * b1 = k * b1 + b1 := by ring
    rw [h1, Finset.sum_range_add, ih]
    have hsplit : (∑ m0 ∈ range b1, ∑ s ∈ range (k + 1), f (m0 + b1 * s)) =
        (∑ m0 ∈ range b1, ∑ s ∈ range k, f (m0 + b1 * s)) +
          ∑ m0 ∈ range b1, f (m0 + b1 * k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m0 _
      rw [Finset.sum_range_succ]
    rw [hsplit]
    congr 1
    apply Finset.sum_congr rfl
    intro m0 _
    congr 1
    ring

lemma pow_factorization_dvd_int (b : ℕ) :
    (p : ℤ) ^ (b.factorization p) ∣ (b : ℤ) :=
  Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd b p)



lemma not_dvd_mul_int (hp : p.Prime) {x y : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) : ¬ (p : ℤ) ∣ x * y := by
  intro h
  have hprime : Prime (p : ℤ) := by
    rw [← Nat.prime_iff_prime_int]; exact hp
  rcases (hprime.dvd_mul.mp h) with h | h
  · exact hx h
  · exact hy h

/-- 거듭제곱합 추정: `v_p(s_j(b)) ≥ v_p(b)` (`j ≥ 2`),
`v_p(s_1(b)) ≥ 1 + v_p(b)`. -/
lemma vpGe_pairSum (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ b j : ℕ, 0 < b → 0 < j →
      VpGe p ((b.factorization p : ℤ) + (if j = 1 then 1 else 0)) (pairSum p b j) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro j hb hj
    by_cases hpb : p ∣ b
    · -- 귀납 단계: b = p * b1
      obtain ⟨b1, rfl⟩ := hpb
      have hb1 : 0 < b1 := by
        by_contra h
        simp [Nat.eq_zero_of_not_pos h] at hb
      have hlt : b1 < p * b1 := by
        have h1 : 1 < p := by omega
        calc b1 = 1 * b1 := (one_mul b1).symm
          _ < p * b1 := (Nat.mul_lt_mul_right hb1).mpr h1
      have ihb := ih b1 hlt j hb1 hj
      set t := (p * b1).factorization p with ht_def
      have ht : t = b1.factorization p + 1 := by
        rw [ht_def, Nat.factorization_mul hp.pos.ne' hb1.ne']
        simp only [Nat.Prime.factorization_self hp, Finsupp.add_apply]
        omega
      -- 오차 추정
      have herr : VpGe p ((t : ℤ) + (if j = 1 then 1 else 0))
          (pairSum p (p * b1) j - p * pairSum p b1 j) := by
        have hsum_eq : pairSum p (p * b1) j - p * pairSum p b1 j =
            ∑ u ∈ range ((p - 1) / 2), ∑ m0 ∈ range b1,
              ((∑ s ∈ range p, (pairW p (p * b1) u (m0 + b1 * s)) ^ j) -
                p * (pairW p b1 u m0) ^ j) := by
          rw [pairSum, pairSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro u _
          rw [sum_range_mul_eq (fun m => (pairW p (p * b1) u m) ^ j) b1 p,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [hsum_eq]
        apply vpGe_sum hp
        intro u hu
        rw [Finset.mem_range] at hu
        apply vpGe_sum hp
        intro m0 _
        -- A = u+1+p*m0, B = p*b1
        set A : ℤ := (u + 1 : ℤ) + p * m0 with hA
        set B : ℤ := (p : ℤ) * b1 with hB
        have hE : ∀ s : ℕ, pairDenom p (p * b1) u (m0 + b1 * s) =
            (A + B * s) * (p * B - A - B * s) := by
          intro s
          simp only [pairDenom, hA, hB]
          push_cast
          ring
        have hD0 : pairDenom p (p * b1) u m0 = A * (p * B - A) := by
          simp only [pairDenom, hA, hB]
          push_cast
          ring
        have hDg : pairDenom p b1 u m0 = A * (B - A) := by
          simp only [pairDenom, hA, hB]
          push_cast
          ring
        have hunitE : ∀ s : ℕ, ¬ (p : ℤ) ∣ (A + B * s) * (p * B - A - B * s) := by
          intro s
          rw [← hE s]
          exact pairDenom_not_dvd hp hp5 hu
        have hunitD0 : ¬ (p : ℤ) ∣ A * (p * B - A) := by
          rw [← hD0]
          exact pairDenom_not_dvd hp hp5 hu
        have hunitDg : ¬ (p : ℤ) ∣ A * (B - A) := by
          rw [← hDg]
          exact pairDenom_not_dvd hp hp5 hu
        have hBvd : (p : ℤ) ^ t ∣ B := by
          obtain ⟨c, hc⟩ := pow_factorization_dvd_int (p := p) b1
          refine ⟨c, ?_⟩
          rw [ht, pow_succ', hB, hc]
          ring
        have hdecomp : (∑ s ∈ range p, (pairW p (p * b1) u (m0 + b1 * s)) ^ j) -
            p * (pairW p b1 u m0) ^ j =
            (∑ s ∈ range p, ((1 / (((A + B * s) * (p * B - A - B * s) : ℤ) : ℚ)) ^ j -
              (1 / ((A * (p * B - A) : ℤ) : ℚ)) ^ j)) +
            p * ((1 / ((A * (p * B - A) : ℤ) : ℚ)) ^ j -
              (1 / ((A * (B - A) : ℤ) : ℚ)) ^ j) := by
          have hterm : ∀ s ∈ range p, (pairW p (p * b1) u (m0 + b1 * s)) ^ j =
              (1 / (((A + B * s) * (p * B - A - B * s) : ℤ) : ℚ)) ^ j := by
            intro s _
            rw [pairW, hE s]
          rw [Finset.sum_congr rfl hterm, pairW, hDg, Finset.sum_sub_distrib]
          simp [Finset.sum_const, Finset.card_range]
          ring
        rw [hdecomp]
        apply VpGe.add hp
        · -- Σ_s (f_s - f_0) 부분
          by_cases hj1 : j = 1
          · subst hj1
            simp only [↓reduceIte]
            -- H_s = N_s / (E_s * D0)
            have hHsum : VpGe p 1 (∑ s ∈ range p, (s : ℚ) *
                (((p * B - 2 * A - B * s : ℤ) : ℚ) /
                  (((A + B * s) * (p * B - A - B * s) * (A * (p * B - A)) : ℤ) : ℚ))) := by
              have hH0 : VpGe p 0 (((p * B - 2 * A : ℤ) : ℚ) /
                  ((A * (p * B - A) * (A * (p * B - A)) : ℤ) : ℚ)) :=
                vpGe_int_div_of_not_dvd hp _ (not_dvd_mul_int hp hunitD0 hunitD0)
              have hsum_id : (∑ s ∈ range p, (s : ℚ)) = p * ((p - 1) / 2 : ℕ) := by
                have hnat : (∑ s ∈ range p, s) = p * ((p - 1) / 2) := by
                  rw [Finset.sum_range_id]
                  obtain ⟨n, hn⟩ : ∃ n, p = 2 * n + 1 := by
                    have hodd : Odd p := hp.odd_of_ne_two (by omega)
                    obtain ⟨n, hn⟩ := hodd
                    exact ⟨n, by omega⟩
                  rw [hn]
                  have h1 : (2 * n + 1) * (2 * n + 1 - 1) = 2 * ((2 * n + 1) * n) := by
                    rw [show 2 * n + 1 - 1 = 2 * n by omega]; ring
                  rw [h1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
                  congr 1
                  omega
                have hcast := congrArg (fun m : ℕ => (m : ℚ)) hnat
                rw [Nat.cast_sum] at hcast
                simpa only [Nat.cast_id, Nat.cast_mul] using hcast
              have hdecomp2 : (∑ s ∈ range p, (s : ℚ) *
                  (((p * B - 2 * A - B * s : ℤ) : ℚ) /
                    (((A + B * s) * (p * B - A - B * s) * (A * (p * B - A)) : ℤ) : ℚ))) =
                  (((p * B - 2 * A : ℤ) : ℚ) /
                    ((A * (p * B - A) * (A * (p * B - A)) : ℤ) : ℚ)) *
                    (p * ((p - 1) / 2 : ℕ)) +
                  ∑ s ∈ range p, (s : ℚ) *
                    ((((p * B - 2 * A - B * s : ℤ) : ℚ) /
                      (((A + B * s) * (p * B - A - B * s) * (A * (p * B - A)) : ℤ) : ℚ)) -
                    (((p * B - 2 * A : ℤ) : ℚ) /
                      ((A * (p * B - A) * (A * (p * B - A)) : ℤ) : ℚ))) := by
                rw [← hsum_id, Finset.mul_sum, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro s _
                ring
              rw [hdecomp2]
              apply VpGe.add hp
              · have h1 := (hH0.mul_nat hp ((p - 1) / 2))
                have h2 : VpGe p 1 ((p : ℚ) * ((((p * B - 2 * A : ℤ) : ℚ) /
                    ((A * (p * B - A) * (A * (p * B - A)) : ℤ) : ℚ)) *
                    ((p - 1) / 2 : ℕ))) := by
                  have hp1 : VpGe p 1 (p : ℚ) := by
                    have := vpGe_natCast hp p
                    rwa [Nat.Prime.factorization_self hp] at this
                  have h3 := hp1.mul hp h1
                  convert h3 using 1 <;> ring
                convert h2 using 1
                push_cast
                ring
              · apply vpGe_sum hp
                intro s _
                have hdiff : VpGe p (1 : ℕ)
                    ((((p * B - 2 * A - B * s : ℤ) : ℚ) /
                      (((A + B * s) * (p * B - A - B * s) * (A * (p * B - A)) : ℤ) : ℚ)) -
                    (((p * B - 2 * A : ℤ) : ℚ) /
                      ((A * (p * B - A) * (A * (p * B - A)) : ℤ) : ℚ))) := by
                  apply vpGe_sub_int_div hp
                    (not_dvd_mul_int hp (hunitE s) hunitD0)
                    (not_dvd_mul_int hp hunitD0 hunitD0)
                  refine ⟨-(b1 : ℤ) * s * (A * (p * B - A)) *
                    (A * (p * B - A) + (p * B - 2 * A) * (p * B - 2 * A - B * s)), ?_⟩
                  rw [hB]
                  push_cast
                  ring
                have hmul := hdiff.mul_nat hp s
                convert hmul using 1 <;> ring
            have hdiff_eq : (∑ s ∈ range p,
                ((1 / (((A + B * s) * (p * B - A - B * s) : ℤ) : ℚ)) ^ 1 -
                  (1 / ((A * (p * B - A) : ℤ) : ℚ)) ^ 1)) =
                -(B : ℚ) * (∑ s ∈ range p, (s : ℚ) *
                  (((p * B - 2 * A - B * s : ℤ) : ℚ) /
                    (((A + B * s) * (p * B - A - B * s) * (A * (p * B - A)) : ℤ) : ℚ))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro s _
              have hEne : (((A + B * s) * (p * B - A - B * s) : ℤ) : ℚ) ≠ 0 := by
                intro hcast
                apply hunitE s
                have h0 : (A + B * s) * (p * B - A - B * s) = 0 := by
                  exact_mod_cast hcast
                rw [h0]
                exact dvd_zero _
              have hD0ne : ((A * (p * B - A) : ℤ) : ℚ) ≠ 0 := by
                intro hcast
                apply hunitD0
                have h0 : A * (p * B - A) = 0 := by exact_mod_cast hcast
                rw [h0]
                exact dvd_zero _
              have hED0ne : (((A + B * s) * (p * B - A - B * s) *
                  (A * (p * B - A)) : ℤ) : ℚ) ≠ 0 := by
                rw [Int.cast_mul]
                exact mul_ne_zero hEne hD0ne
              simp only [pow_one]
              field_simp
              push_cast
              ring
            rw [hdiff_eq]
            have hBval : VpGe p (t : ℤ) (B : ℚ) := by
              have h := vpGe_natCast hp (p * b1)
              have hcast : ((p * b1 : ℕ) : ℚ) = (B : ℚ) := by
                rw [hB]
                push_cast
                ring
              rw [hcast] at h
              exact h
            have hprod := (hBval.mul hp hHsum).neg hp
            convert hprod using 1
            ring
          · simp only [hj1, ↓reduceIte, add_zero]
            apply vpGe_sum hp
            intro s _
            have hdvd : (p : ℤ) ^ t ∣
                (A + B * s) * (p * B - A - B * s) - A * (p * B - A) := by
              have h1 := hBvd.mul_right ((s : ℤ) * (p * B - 2 * A - B * s))
              convert h1 using 1
              ring
            have h := vpGe_one_div_pow_sub hp (hunitE s) hunitD0 hdvd (j := j)
            rw [one_div_pow, one_div_pow]
            exact h
        · -- p * (f_0 - g) 부분
          have hdvd : (p : ℤ) ^ t ∣ A * (p * B - A) - A * (B - A) := by
            have h1 := (hBvd.mul_left A).mul_right ((p : ℤ) - 1)
            convert h1 using 1
            ring
          have hdiff : VpGe p (t : ℤ)
              ((1 / ((A * (p * B - A) : ℤ) : ℚ)) ^ j -
                (1 / ((A * (B - A) : ℤ) : ℚ)) ^ j) := by
            have h := vpGe_one_div_pow_sub hp hunitD0 hunitDg hdvd (j := j)
            rw [one_div_pow, one_div_pow]
            exact h
          have hp1 : VpGe p 1 (p : ℚ) := by
            have := vpGe_natCast hp p
            rwa [Nat.Prime.factorization_self hp] at this
          have hprod := hp1.mul hp hdiff
          apply hprod.mono hp
          by_cases hj1 : j = 1 <;> simp [hj1] <;> omega
      have hmain : VpGe p ((t : ℤ) + (if j = 1 then 1 else 0))
          ((p : ℚ) * pairSum p b1 j) := by
        have hp1 : VpGe p 1 (p : ℚ) := by
          have := vpGe_natCast hp p
          rwa [Nat.Prime.factorization_self hp] at this
        have hprod := hp1.mul hp ihb
        convert hprod using 1
        rw [ht]
        push_cast
        ring
      have hsum := herr.add hp hmain
      convert hsum using 1
      ring
    · -- 기초 단계: p ∤ b
      have ht0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
      rw [ht0]
      by_cases hj1 : j = 1
      · subst hj1
        simp only [↓reduceIte, Nat.cast_zero, zero_add]
        have hterm : ∀ u ∈ range ((p - 1) / 2), ∀ m ∈ range b,
            VpGe p 1 (pairW p b u m + 1 / ((u + 1 : ℕ) : ℚ) ^ 2) := by
          intro u hu m _
          rw [Finset.mem_range] at hu
          set A : ℤ := (u + 1 : ℤ) with hA
          have hD : pairDenom p b u m = (A + p * m) * (p * ((b : ℤ) - m) - A) := by
            simp only [pairDenom, hA]
          have hunitD : ¬ (p : ℤ) ∣ pairDenom p b u m :=
            pairDenom_not_dvd hp hp5 hu
          have hunitA : ¬ (p : ℤ) ∣ A ^ 2 := by
            have hprime : Prime (p : ℤ) := by
              rw [← Nat.prime_iff_prime_int]; exact hp
            intro hdvd
            have hdvd' := hprime.dvd_of_dvd_pow hdvd
            rw [hA] at hdvd'
            have : p ∣ u + 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd')
            have hle := Nat.le_of_dvd (by omega) this
            omega
          have hdvd : (p : ℤ) ^ 1 ∣ A ^ 2 + pairDenom p b u m := by
            refine ⟨A * ((b : ℤ) - m) - m * A + p * m * ((b : ℤ) - m), ?_⟩
            rw [hD]
            push_cast
            ring
          have h := vpGe_of_dvd_int_div hp hdvd (not_dvd_mul_int hp hunitD hunitA)
          have heq : pairW p b u m + 1 / ((u + 1 : ℕ) : ℚ) ^ 2 =
              ((A ^ 2 + pairDenom p b u m : ℤ) : ℚ) /
                ((pairDenom p b u m * A ^ 2 : ℤ) : ℚ) := by
            have hDne : ((pairDenom p b u m : ℤ) : ℚ) ≠ 0 := by
              exact_mod_cast pairDenom_ne_zero hp hp5 hu
            have hAne : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            rw [pairW, hA]
            field_simp
            push_cast
            ring
          rw [heq]
          exact h
        have hsum : VpGe p 1 (pairSum p b 1 +
            b * ∑ u ∈ range ((p - 1) / 2), 1 / ((u + 1 : ℕ) : ℚ) ^ 2) := by
          have heq : pairSum p b 1 +
              b * ∑ u ∈ range ((p - 1) / 2), 1 / ((u + 1 : ℕ) : ℚ) ^ 2 =
              ∑ u ∈ range ((p - 1) / 2), ∑ m ∈ range b,
                (pairW p b u m + 1 / ((u + 1 : ℕ) : ℚ) ^ 2) := by
            rw [pairSum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro u _
            have hconst : (b : ℚ) * (1 / ((u + 1 : ℕ) : ℚ) ^ 2) =
                ∑ m ∈ range b, 1 / ((u + 1 : ℕ) : ℚ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [hconst, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro m _
            simp
          rw [heq]
          apply vpGe_sum hp
          intro u hu
          apply vpGe_sum hp
          intro m hm
          exact hterm u hu m hm
        have hhalf := (vpGe_half_inv_sq hp hp5).mul_nat hp b
        have hsub := hsum.sub hp hhalf
        convert hsub using 1
        ring
      · simp only [hj1, ↓reduceIte, Nat.cast_zero, zero_add]
        rw [pairSum]
        apply vpGe_sum hp
        intro u hu
        rw [Finset.mem_range] at hu
        apply vpGe_sum hp
        intro m _
        exact vpGe_pairW_pow hp hp5 hu



/-- `τ_k` (pairW들의 기본대칭식) 추정. -/
lemma vpGe_esymm_pairW (hp : p.Prime) (hp5 : 5 ≤ p) {b : ℕ} (hb : 0 < b)
    (k : ℕ) (hk : 0 < k) :
    VpGe p ((b.factorization p : ℤ) + 3 - 2 * k)
      (MvPolynomial.eval (fun x : Fin ((p - 1) / 2) × Fin b =>
          pairW p b x.1.val x.2.val)
        (MvPolynomial.esymm (Fin ((p - 1) / 2) × Fin b) ℚ k)) := by
  set w : Fin ((p - 1) / 2) × Fin b → ℚ :=
    fun x => pairW p b x.1.val x.2.val with hw
  set τ : ℕ → ℚ := fun i =>
    MvPolynomial.eval w (MvPolynomial.esymm (Fin ((p - 1) / 2) × Fin b) ℚ i) with hτ
  have hτ_int : ∀ i : ℕ, VpGe p 0 (τ i) := by
    intro i
    have heq : τ i = ∑ T ∈ Finset.powersetCard i Finset.univ, ∏ x ∈ T, w x := by
      simp [hτ, MvPolynomial.esymm, map_sum, map_prod]
    rw [heq]
    apply vpGe_sum hp
    intro T _
    have h := vpGe_prod hp T (t := 0) (f := w) (fun x _ => by
      have h1 := vpGe_pairW_pow hp hp5 (j := 1) (b := b) (u := x.1.val)
        (m := x.2.val) x.1.isLt
      simpa [hw] using h1)
    simpa using h
  have hpsum : ∀ j : ℕ,
      MvPolynomial.eval w (MvPolynomial.psum (Fin ((p - 1) / 2) × Fin b) ℚ j) =
        pairSum p b j := by
    intro j
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X, hw]
    rw [pairSum, Fintype.sum_prod_type,
      Fin.sum_univ_eq_sum_range (fun u => ∑ m : Fin b, (pairW p b u m.val) ^ j)
        ((p - 1) / 2)]
    apply Finset.sum_congr rfl
    intro u _
    rw [Fin.sum_univ_eq_sum_range (fun m => (pairW p b u m) ^ j) b]
  by_cases hk1 : k = 1
  · subst hk1
    have hτ1 : τ 1 = pairSum p b 1 := by
      have h1 : τ 1 =
          MvPolynomial.eval w (MvPolynomial.psum (Fin ((p - 1) / 2) × Fin b) ℚ 1) := by
        simp only [hτ, MvPolynomial.esymm_one, MvPolynomial.psum_one]
      rw [h1, hpsum]
    have h := vpGe_pairSum hp hp5 b 1 hb (by norm_num)
    rw [← hτ1] at h
    convert h using 1
    simp
    ring
  · have hk2 : 2 ≤ k := by omega
    -- Newton 항등식
    have hnewton := congrArg (MvPolynomial.eval w)
      (MvPolynomial.mul_esymm_eq_sum (Fin ((p - 1) / 2) × Fin b) ℚ k)
    simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at hnewton
    -- 오른쪽 각 항의 추정
    have hRHS : VpGe p (b.factorization p : ℤ)
        ((-1 : ℚ) ^ (k + 1) *
          ∑ a ∈ Finset.antidiagonal k with a.1 < k,
            (-1 : ℚ) ^ a.1 * τ a.1 * pairSum p b a.2) := by
      have hsign : VpGe p 0 ((-1 : ℚ) ^ (k + 1)) := by
        have h := (vpGe_of_int hp (-1)).pow_nat hp (k + 1)
        simpa using h
      have hsum : VpGe p (b.factorization p : ℤ)
          (∑ a ∈ Finset.antidiagonal k with a.1 < k,
            (-1 : ℚ) ^ a.1 * τ a.1 * pairSum p b a.2) := by
        apply vpGe_sum hp
        intro a ha
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        have ha2 : 0 < a.2 := by omega
        have hsign' : VpGe p 0 ((-1 : ℚ) ^ a.1) := by
          have h := (vpGe_of_int hp (-1)).pow_nat hp a.1
          simpa using h
        have hs : VpGe p (b.factorization p : ℤ) (pairSum p b a.2) := by
          have h := vpGe_pairSum hp hp5 b a.2 hb ha2
          apply h.mono hp
          by_cases h1 : a.2 = 1 <;> simp [h1]
        have hprod := (hsign'.mul hp (hτ_int a.1)).mul hp hs
        convert hprod using 1
        ring
      have hprod := hsign.mul hp hsum
      convert hprod using 1
      ring
    have hkτ : VpGe p (b.factorization p : ℤ) ((k : ℚ) * τ k) := by
      have hRHS' : VpGe p (b.factorization p : ℤ)
          ((-1 : ℚ) ^ (k + 1) *
            ∑ a ∈ Finset.antidiagonal k with a.1 < k,
              (-1 : ℚ) ^ a.1 *
                MvPolynomial.eval w
                  (MvPolynomial.esymm (Fin ((p - 1) / 2) × Fin b) ℚ a.1) *
                MvPolynomial.eval w
                  (MvPolynomial.psum (Fin ((p - 1) / 2) × Fin b) ℚ a.2)) := by
        convert hRHS using 1
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [hpsum]
      rw [hnewton]
      exact hRHS'
    have hdiv := hkτ.div_nat_factorization hp hk
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne' : (k : ℚ) ≠ 0)] at hdiv
    apply hdiv.mono hp
    -- v_p(k) ≤ 2k - 3
    have hvk : (k.factorization p : ℤ) ≤ 2 * k - 3 := by
      by_cases hk2' : k = 2
      · subst hk2'
        have h0 : Nat.factorization 2 p = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hdvd
          have hle := Nat.le_of_dvd (by norm_num) hdvd
          omega
        rw [h0]
        norm_num
      · have hk3 : 3 ≤ k := by omega
        have h1 : p ^ (k.factorization p) ≤ k :=
          Nat.le_of_dvd hk (Nat.ordProj_dvd k p)
        have h2 : k.factorization p < 2 ^ (k.factorization p) :=
          Nat.lt_two_pow_self
        have h3 : 2 ^ (k.factorization p) ≤ p ^ (k.factorization p) :=
          Nat.pow_le_pow_left (by omega) _
        have h4 : k.factorization p < k := lt_of_lt_of_le h2 (le_trans h3 h1)
        omega
    omega

/-- 대칭 곱 `∏ (1 + p²ac · pairW) - 1`의 추정. -/
lemma vpGe_prod_pairW_sub_one (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℕ}
    (hb : 0 < b) (hba : b < a) :
    VpGe p (3 + ((a * b * (a - b)).factorization p : ℤ))
      ((∏ x : Fin ((p - 1) / 2) × Fin b,
          (1 + ((p : ℚ) ^ 2 * a * (a - b)) * pairW p b x.1.val x.2.val)) - 1) := by
  set w : Fin ((p - 1) / 2) × Fin b → ℚ :=
    fun x => pairW p b x.1.val x.2.val with hw
  set U : ℚ := (p : ℚ) ^ 2 * a * (a - b) with hU
  set τ : ℕ → ℚ := fun i =>
    MvPolynomial.eval w (MvPolynomial.esymm (Fin ((p - 1) / 2) × Fin b) ℚ i) with hτ
  set N := Fintype.card (Fin ((p - 1) / 2) × Fin b) with hN
  have hexp : (∏ x : Fin ((p - 1) / 2) × Fin b, (1 + U * w x)) =
      ∑ k ∈ range (N + 1), τ k * U ^ k := by
    have h1 : (∏ x : Fin ((p - 1) / 2) × Fin b, (1 + U * w x)) =
        ∑ T ∈ Finset.powerset Finset.univ, U ^ T.card * ∏ x ∈ T, w x := by
      have hcomm : (∏ x : Fin ((p - 1) / 2) × Fin b, (1 + U * w x)) =
          ∏ x : Fin ((p - 1) / 2) × Fin b, (U * w x + 1) :=
        Finset.prod_congr rfl (fun x _ => by ring)
      rw [hcomm, Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
        Finset.prod_const]
    rw [h1, Finset.powerset_card_biUnion, Finset.sum_biUnion, Finset.card_univ,
      ← hN]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hτk : τ k = ∑ T ∈ Finset.powersetCard k Finset.univ, ∏ x ∈ T, w x := by
        simp [hτ, MvPolynomial.esymm, map_sum, map_prod]
      rw [hτk, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.mem_powersetCard] at hT
      rw [hT.2]
      ring
    · intro k _ l _ hkl
      exact Finset.disjoint_powersetCard_of_ne hkl _ _
  have hsub : (∏ x : Fin ((p - 1) / 2) × Fin b, (1 + U * w x)) - 1 =
      ∑ k ∈ range N, τ (k + 1) * U ^ (k + 1) := by
    rw [hexp, Finset.sum_range_succ']
    have hτ0 : τ 0 = 1 := by
      simp [hτ, MvPolynomial.esymm_zero]
    rw [hτ0]
    simp
  have hfact : (a * b * (a - b)).factorization p =
      a.factorization p + b.factorization p + (a - b).factorization p := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) hb.ne') (by omega),
      Nat.factorization_mul (by omega) hb.ne']
    simp [add_assoc]
  have hUval : VpGe p (2 + a.factorization p + (a - b).factorization p : ℤ) U := by
    have hnat : U = ((p ^ 2 * a * (a - b) : ℕ) : ℚ) := by
      rw [hU]
      push_cast
      rw [Nat.cast_sub hba.le]
    rw [hnat]
    have h := vpGe_natCast hp (p ^ 2 * a * (a - b))
    have hfactU : (p ^ 2 * a * (a - b)).factorization p =
        2 + a.factorization p + (a - b).factorization p := by
      rw [Nat.factorization_mul
          (Nat.mul_ne_zero (pow_ne_zero 2 hp.pos.ne') (by omega)) (by omega),
        Nat.factorization_mul (pow_ne_zero 2 hp.pos.ne') (by omega),
        Nat.factorization_pow]
      simp [Nat.Prime.factorization_self hp, add_assoc]
    rw [hfactU] at h
    convert h using 1
    push_cast
    ring
  rw [show (∏ x : Fin ((p - 1) / 2) × Fin b,
        (1 + ((p : ℚ) ^ 2 * a * (a - b)) * pairW p b x.1.val x.2.val)) - 1 =
      (∏ x : Fin ((p - 1) / 2) × Fin b, (1 + U * w x)) - 1 from rfl, hsub]
  apply vpGe_sum hp
  intro k _
  have hτk := vpGe_esymm_pairW hp hp5 hb (k + 1) (by omega)
  have hUk := hUval.pow_nat hp (k + 1)
  have hprod := hτk.mul hp hUk
  apply hprod.mono hp
  rw [hfact]
  have hva : (0 : ℤ) ≤ a.factorization p := by positivity
  have hvc : (0 : ℤ) ≤ (a - b).factorization p := by positivity
  have hk0 : (0 : ℤ) ≤ k := by positivity
  push_cast
  nlinarith [mul_nonneg hk0 (add_nonneg hva hvc)]



/-- `∏_{m<n}∏_{u=1}^{p-1} (u+pm)` : `pn` 이하 단위들의 곱. -/
def unitProd (p n : ℕ) : ℕ :=
  ∏ m ∈ range n, ∏ u ∈ range (p - 1), ((u + 1) + p * m)

lemma unitProd_pos (p n : ℕ) : 0 < unitProd p n := by
  apply Finset.prod_pos
  intro m _
  apply Finset.prod_pos
  intro u _
  omega

/-- `(pn)! = unitProd p n * p^n * n!`. -/
lemma factorial_mul_eq (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    (p * n).factorial = unitProd p n * p ^ n * n.factorial := by
  have hunit : unitProd p n =
      ∏ i ∈ (range (p * n)).filter (fun i => ¬ p ∣ i + 1), (i + 1) := by
    rw [unitProd, ← Finset.prod_product']
    apply Finset.prod_bij' (fun x _ => p * x.1 + x.2) (fun i _ => (i / p, i % p))
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · have h1 : p * x.1 + x.2 < p * x.1 + p := by omega
        have h2 : p * x.1 + p = p * (x.1 + 1) := by ring
        have h3 : p * (x.1 + 1) ≤ p * n := Nat.mul_le_mul_left p (by omega)
        omega
      · intro hdvd
        have h1 : p ∣ x.2 + 1 := by
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q - x.1, ?_⟩
          rw [Nat.mul_sub]
          omega
        have hle := Nat.le_of_dvd (by omega) h1
        omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      constructor
      · rw [Nat.div_lt_iff_lt_mul hp.pos, Nat.mul_comm]
        exact hi.1
      · have hmod : i % p < p := Nat.mod_lt i hp.pos
        by_contra hge
        push_neg at hge
        have hmod_eq : i % p = p - 1 := by omega
        apply hi.2
        refine ⟨i / p + 1, ?_⟩
        have hdiv := Nat.div_add_mod i p
        rw [mul_add, mul_one]
        omega
    · intro x hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      have hu : x.2 < p := by omega
      have hdiv : (p * x.1 + x.2) / p = x.1 := by
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hu, add_zero]
      have hmod : (p * x.1 + x.2) % p = x.2 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      exact Prod.ext hdiv hmod
    · intro i _
      exact Nat.div_add_mod i p
    · intro x _
      ring
  have hmult : (∏ i ∈ (range (p * n)).filter (fun i => p ∣ i + 1), (i + 1)) =
      p ^ n * n.factorial := by
    have hbij : (∏ j ∈ range n, p * (j + 1)) =
        ∏ i ∈ (range (p * n)).filter (fun i => p ∣ i + 1), (i + 1) := by
      apply Finset.prod_bij' (fun j _ => p * j + (p - 1))
        (fun i _ => (i + 1) / p - 1)
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_filter, Finset.mem_range]
        constructor
        · have h1 : p * j + p = p * (j + 1) := by ring
          have h2 : p * (j + 1) ≤ p * n := Nat.mul_le_mul_left p (by omega)
          omega
        · refine ⟨j + 1, ?_⟩
          rw [mul_add, mul_one]
          omega
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        have h1 : (i + 1) / p ≤ n := by
          apply Nat.div_le_of_le_mul
          have := hi.1
          omega
        have hn : 0 < n := by
          by_contra h
          simp [Nat.eq_zero_of_not_pos h] at hi
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        have h1 : p * j + (p - 1) + 1 = p * (j + 1) := by
          rw [mul_add, mul_one]
          omega
        rw [h1, Nat.mul_div_cancel_left _ hp.pos]
        omega
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨q, hq⟩ := hi.2
        have hq1 : 1 ≤ q := by
          by_contra h
          simp [Nat.eq_zero_of_not_pos h] at hq
        have hdiv : (i + 1) / p = q := by
          rw [hq, Nat.mul_div_cancel_left _ hp.pos]
        rw [hdiv]
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [mul_add, mul_one] at hq
        omega
      · intro j _
        rw [mul_add, mul_one]
        omega
    rw [← hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Nat.factorial_eq_prod_range_add_one]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (range (p * n))
    (fun i => p ∣ i + 1) (fun i => i + 1)
  rw [Nat.factorial_eq_prod_range_add_one, ← hsplit, hmult, ← hunit]
  ring



/-- `C(pa,pb)/C(a,b) = unitProd p a / (unitProd p b * unitProd p (a-b))`. -/
lemma choose_ratio_eq_unitProd (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℕ}
    (hb : 0 < b) (hba : b < a) :
    (Nat.choose (p * a) (p * b) : ℚ) / Nat.choose a b =
      unitProd p a / (unitProd p b * unitProd p (a - b)) := by
  have h1 : Nat.choose (p * a) (p * b) * (p * b).factorial *
      (p * a - p * b).factorial = (p * a).factorial :=
    Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left p hba.le)
  have h2 : Nat.choose a b * b.factorial * (a - b).factorial = a.factorial :=
    Nat.choose_mul_factorial_mul_factorial hba.le
  have hpa : p * a - p * b = p * (a - b) := by
    rw [Nat.mul_sub]
  rw [hpa, factorial_mul_eq hp hp5 a, factorial_mul_eq hp hp5 b,
    factorial_mul_eq hp hp5 (a - b)] at h1
  have h1' : (Nat.choose (p * a) (p * b) : ℚ) *
      (unitProd p b * p ^ b * b.factorial) *
      (unitProd p (a - b) * p ^ (a - b) * (a - b).factorial) =
      unitProd p a * p ^ a * a.factorial := by
    have hcast := congrArg (fun m : ℕ => (m : ℚ)) h1
    push_cast at hcast
    convert hcast using 1 <;> ring
  have h2' : (Nat.choose a b : ℚ) * b.factorial * (a - b).factorial =
      a.factorial := by
    have hcast := congrArg (fun m : ℕ => (m : ℚ)) h2
    push_cast at hcast
    convert hcast using 1 <;> ring
  have hne : ∀ m : ℕ, (unitProd p m : ℚ) ≠ 0 := fun m =>
    by exact_mod_cast (unitProd_pos p m).ne'
  have hfact_ne : ∀ m : ℕ, (m.factorial : ℚ) ≠ 0 := fun m =>
    by exact_mod_cast (Nat.factorial_pos m).ne'
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hchoose_ne : (Nat.choose a b : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hba.le).ne'
  have hpow : (p : ℚ) ^ a = p ^ b * p ^ (a - b) := by
    rw [← pow_add]
    congr 1
    omega
  field_simp [hne b, hne (a - b), hfact_ne b, hfact_ne (a - b), hchoose_ne,
    pow_ne_zero b hp_ne, pow_ne_zero (a - b) hp_ne]
  rw [hpow] at h1'
  have hP : ((p : ℚ) ^ b * p ^ (a - b) * b.factorial * (a - b).factorial) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero b hp_ne)
      (pow_ne_zero (a - b) hp_ne)) (hfact_ne b)) (hfact_ne (a - b))
  refine mul_right_cancel₀ hP ?_
  linear_combination h1' - (unitProd p a * p ^ b * p ^ (a - b)) * h2'

/-- unitProd 비율을 이중곱으로. -/
lemma unitProd_ratio_eq_prod (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℕ}
    (hb : 0 < b) (hba : b < a) :
    (unitProd p a : ℚ) / (unitProd p b * unitProd p (a - b)) =
      ∏ m ∈ range b, ∏ u ∈ range (p - 1),
        (1 + ((p : ℚ) * (a - b)) / (((u + 1 : ℕ) : ℚ) + p * m)) := by
  have hsplit : unitProd p a = unitProd p (a - b) *
      ∏ m ∈ range b, ∏ u ∈ range (p - 1), ((u + 1) + p * ((a - b) + m)) := by
    conv_lhs => rw [show a = (a - b) + b by omega]
    rw [unitProd, Finset.prod_range_add]
    rfl
  have hne : ∀ m : ℕ, (unitProd p m : ℚ) ≠ 0 := fun m =>
    by exact_mod_cast (unitProd_pos p m).ne'
  have hcast : (unitProd p a : ℚ) = unitProd p (a - b) *
      ∏ m ∈ range b, ∏ u ∈ range (p - 1),
        (((u + 1) + p * ((a - b) + m) : ℕ) : ℚ) := by
    have h := congrArg (fun m : ℕ => (m : ℚ)) hsplit
    push_cast at h
    rw [h]
    congr 1
    apply Finset.prod_congr rfl
    intro m _
    apply Finset.prod_congr rfl
    intro u _
    push_cast
    ring
  rw [hcast]
  have hunit_b : (unitProd p b : ℚ) =
      ∏ m ∈ range b, ∏ u ∈ range (p - 1), (((u + 1) + p * m : ℕ) : ℚ) := by
    rw [unitProd, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro m _
    rw [Nat.cast_prod]
  rw [hunit_b, mul_comm (unitProd p (a - b) : ℚ) _,
    mul_div_mul_right _ _ (hne (a - b)), ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro m _
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro u _
  have hden : (((u + 1) + p * m : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  push_cast
  rw [Nat.cast_sub hba.le]
  push_cast
  ring

/-- 이중곱을 `(u,m) ↔ (p-1-u, b-1-m)`로 짝짓기. -/
lemma prod_eq_pair_prod (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℕ}
    (hb : 0 < b) (hba : b < a) :
    (∏ m ∈ range b, ∏ u ∈ range (p - 1),
        (1 + ((p : ℚ) * (a - b)) / (((u + 1 : ℕ) : ℚ) + p * m))) =
      ∏ x : Fin ((p - 1) / 2) × Fin b,
        (1 + ((p : ℚ) ^ 2 * a * (a - b)) * pairW p b x.1.val x.2.val) := by
  obtain ⟨n, hn⟩ : ∃ n, p = 2 * n + 1 := by
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨n, hn⟩ := hodd
    exact ⟨n, by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hhalf : (p - 1) / 2 = n := by omega
  set f : ℕ → ℕ → ℚ := fun u m =>
    1 + ((p : ℚ) * (a - b)) / (((u + 1 : ℕ) : ℚ) + p * m) with hf
  rw [hhalf]
  have hsecond : (∏ u ∈ range n, ∏ m ∈ range b, f (n + u) m) =
      ∏ u ∈ range n, ∏ m ∈ range b, f (2 * n - 1 - u) (b - 1 - m) := by
    rw [← Finset.prod_range_reflect (fun u => ∏ m ∈ range b, f (n + u) m) n]
    apply Finset.prod_congr rfl
    intro u hu
    rw [Finset.mem_range] at hu
    rw [← Finset.prod_range_reflect (fun m => f (n + (n - 1 - u)) m) b]
    apply Finset.prod_congr rfl
    intro m _
    have heq : n + (n - 1 - u) = 2 * n - 1 - u := by omega
    rw [heq]
  have hLHS : (∏ m ∈ range b, ∏ u ∈ range (p - 1), f u m) =
      ∏ u ∈ range n, ∏ m ∈ range b, (f u m * f (2 * n - 1 - u) (b - 1 - m)) := by
    rw [Finset.prod_comm, show p - 1 = n + n by omega, Finset.prod_range_add,
      hsecond, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro u _
    rw [← Finset.prod_mul_distrib]
  have hpair : ∀ u ∈ range n, ∀ m ∈ range b,
      f u m * f (2 * n - 1 - u) (b - 1 - m) =
        1 + ((p : ℚ) ^ 2 * a * (a - b)) * pairW p b u m := by
    intro u hu m hm
    rw [Finset.mem_range] at hu hm
    set i : ℚ := ((u + 1 : ℕ) : ℚ) + p * m with hi_def
    have hi_ne : i ≠ 0 := by
      rw [hi_def]
      positivity
    have hi_lt : i < p * b := by
      have hnat : (u + 1) + p * m < p * b := by
        have h1 : u + 1 < p := by omega
        calc (u + 1) + p * m < p + p * m := by omega
          _ = p * (m + 1) := by ring
          _ ≤ p * b := Nat.mul_le_mul_left p (by omega)
      have hcast : (((u + 1) + p * m : ℕ) : ℚ) < ((p * b : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hcast
      convert hcast using 1
      rw [hi_def]
      push_cast
      ring
    have hpb_ne : (p : ℚ) * b - i ≠ 0 := by
      have : (0 : ℚ) < p * b - i := by linarith [hi_lt]
      exact ne_of_gt this
    have hp_eq : (p : ℚ) = 2 * n + 1 := by
      rw [hn]
      push_cast
      ring
    have hden2 : (((2 * n - 1 - u + 1 : ℕ)) : ℚ) + p * ((b - 1 - m : ℕ) : ℚ) =
        p * b - i := by
      have e1 : 2 * n - 1 - u + 1 = 2 * n - u := by omega
      rw [e1, Nat.cast_sub (by omega : u ≤ 2 * n),
        Nat.cast_sub (by omega : m ≤ b - 1)]
      rw [hi_def, hp_eq]
      push_cast
      rw [show ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 by
        rw [Nat.cast_sub hb]; simp]
      ring
    have hpairDenom : ((pairDenom p b u m : ℤ) : ℚ) = i * (p * b - i) := by
      simp only [pairDenom]
      rw [hi_def]
      push_cast
      ring
    have hf1 : f u m = 1 + ((p : ℚ) * (a - b)) / i := rfl
    have hf2 : f (2 * n - 1 - u) (b - 1 - m) =
        1 + ((p : ℚ) * (a - b)) / (p * b - i) := by
      rw [hf]
      simp only []
      rw [hden2]
    rw [hf1, hf2, pairW, hpairDenom]
    field_simp
    ring
  rw [show (∏ m ∈ range b, ∏ u ∈ range (p - 1),
        (1 + ((p : ℚ) * (a - b)) / (((u + 1 : ℕ) : ℚ) + p * m))) =
      ∏ m ∈ range b, ∏ u ∈ range (p - 1), f u m from rfl, hLHS]
  rw [Fintype.prod_prod_type,
    Fin.prod_univ_eq_prod_range
      (fun u => ∏ m : Fin b, (1 + ((p : ℚ) ^ 2 * a * (a - b)) *
        pairW p b u m.val)) n]
  apply Finset.prod_congr rfl
  intro u hu
  rw [Fin.prod_univ_eq_prod_range
    (fun m => 1 + ((p : ℚ) ^ 2 * a * (a - b)) * pairW p b u m) b]
  apply Finset.prod_congr rfl
  intro m hm
  exact hpair u hu m hm

/-- Jacobsthal 합동식 (비율형), 무조건 증명. -/
theorem jacobsthal_proved (hp : p.Prime) (hp5 : 5 ≤ p) : Jacobsthal p := by
  intro a b hb hba
  rw [choose_ratio_eq_unitProd hp hp5 hb hba,
    unitProd_ratio_eq_prod hp hp5 hb hba,
    prod_eq_pair_prod hp hp5 hb hba]
  exact vpGe_prod_pairW_sub_one hp hp5 hb hba

/-- 본 정리 (무조건): `F(np^r) - F(np^(r-1))`는 정수이고 `p^(3r)`로 나눠진다. -/
theorem main (hp : p.Prime) (hp5 : 5 ≤ p)
    {K : ℕ} {ε : ℤ} {m n r : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hm : 4 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ z : ℤ, F K ε m (n * p ^ r) - F K ε m (n * p ^ (r - 1)) = (z : ℚ) ∧
      (p : ℤ) ^ (3 * r) ∣ z :=
  main_of_jacobsthal hp hp5 (jacobsthal_proved hp hp5) hε hm hn hr

/-- 본 정리 (무조건, 분리형). -/
theorem main' (hp : p.Prime) (hp5 : 5 ≤ p)
    {K : ℕ} {ε : ℤ} {m n r : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hm : 4 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (∃ z : ℤ, F K ε m (n * p ^ r) = z) ∧
    (∃ z : ℤ, F K ε m (n * p ^ (r - 1)) = z) ∧
    VpGe p (3 * r) (F K ε m (n * p ^ r) - F K ε m (n * p ^ (r - 1))) :=
  main_of_jacobsthal' hp hp5 (jacobsthal_proved hp hp5) hε hm hn hr


end JacobsthalProof

end A361883
