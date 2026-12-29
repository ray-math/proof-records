import Bound

/-!
# A336687: reflection checker for the finite range

`fC` computes `f n = τ (σ₁ n) * σ₁ (τ n)` by trial division
(structural recursion on fuel, so it is kernel/native computable).
Soundness: `fC_eq_f : 0 < n → fC n = f n`.

Finite checks (see `Main.lean`):
* `checkLoop 1287565 40001 = true` gives `f n < n` for `40001 ≤ n < 1327566`;
* `checkOrbits = true` gives `f^[30] n ∈ cycleList` for `1 ≤ n ≤ 40000`.

Kernel `decide` timing (measured 2026-12-29): 1000 values near `10^6`
took ≈167 s, i.e. ≈0.17 s/value, extrapolating to ≈60 CPU-hours for the
full range — infeasible as a single kernel check. `native_decide`
(compiled checker) does 10000 values near `10^6` in ≈1.5 s, extrapolating
to ≈3 min for the full range, at the cost of the `Lean.ofReduceBool`
axiom. The checker + soundness here are axiom-clean; only the two
finite-check evaluations in `Main.lean` use `native_decide`.
-/

open ArithmeticFunction Finset
open scoped sigma

namespace A336687

/-- Trial division: smallest divisor `≥ d` of `n`, or `n` if none up to `√n`.
    Steps `2, 3, 5, 7, …`. Fuel-bounded structural recursion. -/
def minFacAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel + 1, d, n =>
    if n < d * d then n
    else if n % d = 0 then d
    else minFacAux fuel (if d = 2 then 3 else d + 2) n

/-- Computable smallest prime factor (for `n ≥ 2`). -/
def minFacC (n : ℕ) : ℕ := if n < 2 then n else minFacAux n 2 n

/-- `strip fuel p n = (e, m)` with `n = p ^ e * m`, `¬ p ∣ m`. -/
def strip : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n => (0, n)
  | fuel + 1, p, n =>
    if n % p = 0 then
      let (e, m) := strip fuel p (n / p)
      (e + 1, m)
    else (0, n)

/-- `geom p e = 1 + p + … + p ^ e`. -/
def geom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, e + 1 => p * geom p e + 1

/-- Simultaneous `(τ n, σ₁ n)` by prime factorization. -/
def tauSigmaF : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | fuel + 1, n =>
    if n ≤ 1 then (n, n)
    else
      let p := minFacC n
      let (e, m) := strip fuel p n
      let (t, s) := tauSigmaF fuel m
      ((e + 1) * t, geom p e * s)

def tauC (n : ℕ) : ℕ := (tauSigmaF (n + 1) n).1
def sigmaC (n : ℕ) : ℕ := (tauSigmaF (n + 1) n).2

/-- Computable `f`. -/
def fC (n : ℕ) : ℕ :=
  let (t, s) := tauSigmaF (n + 1) n
  tauC s * sigmaC t

/-- Check `fC n < n` for `n ∈ [a, a + k)`. -/
def checkLoop : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, n => fC n < n && checkLoop fuel (n + 1)

/-- The 15 elements of the 7 cycles. -/
def cycleList : List ℕ :=
  [1, 468, 3240, 2184, 3528, 2700, 2912, 270, 930, 837, 896, 992, 1008, 1152, 960]

/-- Check that iterating `fC` 30 times from every `1 ≤ n ≤ 40000`
    lands in `cycleList`. -/
def checkOrbits : Bool :=
  (List.range 40000).all fun i => cycleList.contains (fC^[30] (i + 1))

/-! ## Soundness of `minFacC` -/

private theorem minFacAux_spec :
    ∀ (fuel d n : ℕ), 2 ≤ d → (d = 2 ∨ Odd d) → 2 ≤ n → n + 1 ≤ d + fuel →
      (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) →
      minFacAux fuel d n ∣ n ∧ 2 ≤ minFacAux fuel d n ∧
        ∀ m, 2 ≤ m → m < minFacAux fuel d n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d n hd _ hn hfuel hmin
    simp only [minFacAux]
    refine ⟨dvd_refl n, hn, fun m hm2 hmn => hmin m hm2 ?_⟩
    omega
  | succ fuel ih =>
    intro d n hd hdodd hn hfuel hmin
    simp only [minFacAux]
    by_cases hsqrt : n < d * d
    · rw [ite_eq_left hsqrt]
      refine ⟨dvd_refl n, hn, fun m hm2 hmn hmdvd => ?_⟩
      by_cases hmd : m < d
      · exact hmin m hm2 hmd hmdvd
      · -- cofactor k = n / m satisfies 2 ≤ k < d and k ∣ n, contradiction
        obtain ⟨k, hk⟩ := hmdvd
        have hk2 : 2 ≤ k := by
          rcases Nat.lt_or_ge k 2 with h | h
          · interval_cases k <;> simp_all
          · exact h
        have hkd : k < d := by
          by_contra h
          push Not at h
          have : d * d ≤ m * k := Nat.mul_le_mul (by omega) h
          omega
        exact hmin k hk2 hkd ⟨m, by rw [hk, mul_comm]⟩
    · rw [ite_eq_right hsqrt]
      by_cases hmod : n % d = 0
      · rw [ite_eq_left hmod]
        exact ⟨Nat.dvd_of_mod_eq_zero hmod, hd, hmin⟩
      · rw [ite_eq_right hmod]
        set d' := if d = 2 then 3 else d + 2 with hd'
        have hd'2 : 2 ≤ d' := by by_cases h : d = 2 <;> simp [hd', h]
        have hd'odd : d' = 2 ∨ Odd d' := by
          by_cases h : d = 2
          · right; simp only [hd', h, ite_true]; exact ⟨1, rfl⟩
          · right
            rcases hdodd with rfl | ⟨j, hj⟩
            · exact absurd rfl h
            · exact ⟨j + 1, by simp [hd', h]; omega⟩
        have hd'ge : d + 1 ≤ d' := by by_cases h : d = 2 <;> simp [hd', h]
        apply ih d' n hd'2 hd'odd hn (by omega)
        intro m hm2 hmd' hmdvd
        by_cases hmd : m < d
        · exact hmin m hm2 hmd hmdvd
        · by_cases hmeq : m = d
          · subst hmeq
            exact hmod (Nat.mod_eq_zero_of_dvd hmdvd)
          · -- m = d + 1 with d odd ≥ 3, so 2 ∣ m ∣ n, but 2 < d
            have hd3 : 3 ≤ d := by
              rcases hdodd with rfl | ⟨j, hj⟩
              · have hd'3 : d' = 3 := by simp [hd']
                omega
              · omega
            have hm_eq : m = d + 1 := by
              by_cases h : d = 2
              · subst h
                have hd'3 : d' = 3 := by simp [hd']
                omega
              · simp [hd', h] at hmd'; omega
            have h2dvd : 2 ∣ n := by
              rcases hdodd with rfl | ⟨j, hj⟩
              · omega
              · have : 2 ∣ m := ⟨j + 1, by omega⟩
                exact dvd_trans this hmdvd
            exact hmin 2 le_rfl (by omega) h2dvd

theorem minFacC_eq_minFac {n : ℕ} (hn : 2 ≤ n) : minFacC n = n.minFac := by
  have h := minFacAux_spec n 2 n le_rfl (Or.inl rfl) hn (by omega)
    (fun m hm2 hmd => by omega)
  unfold minFacC
  rw [ite_eq_right (by omega)]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    exact h.2.2 n.minFac (Nat.minFac_prime (by omega)).two_le hlt (Nat.minFac_dvd n)
  · exact Nat.minFac_le_of_dvd h.2.1 h.1

theorem minFacC_prime {n : ℕ} (hn : 2 ≤ n) : (minFacC n).Prime := by
  rw [minFacC_eq_minFac hn]
  exact Nat.minFac_prime (by omega)

/-! ## Soundness of `strip` and `geom` -/

private theorem strip_spec :
    ∀ (fuel p n : ℕ), 2 ≤ p → 0 < n → n ≤ 2 ^ fuel →
      n = p ^ (strip fuel p n).1 * (strip fuel p n).2 ∧ ¬ p ∣ (strip fuel p n).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro p n hp hn hle
    have hn1 : n = 1 := by simp at hle; omega
    subst hn1
    simp only [strip, pow_zero, one_mul]
    exact ⟨trivial, by simp [Nat.dvd_one, show p ≠ 1 by omega]⟩
  | succ fuel ih =>
    intro p n hp hn hle
    simp only [strip]
    by_cases hmod : n % p = 0
    · rw [ite_eq_left hmod]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hdiv_le : n / p ≤ 2 ^ fuel := by
        have h1 : n / p ≤ n / 2 := Nat.div_le_div_left hp (by norm_num)
        have h2 : n ≤ 2 ^ (fuel + 1) := hle
        rw [pow_succ] at h2
        omega
      obtain ⟨h_eq, h_not⟩ := ih p (n / p) hp hdiv_pos hdiv_le
      refine ⟨?_, h_not⟩
      show n = p ^ ((strip fuel p (n / p)).1 + 1) * (strip fuel p (n / p)).2
      rw [pow_succ, mul_comm (p ^ (strip fuel p (n / p)).1) p, mul_assoc, ← h_eq,
        Nat.mul_div_cancel' hdvd]
    · rw [ite_eq_right hmod]
      exact ⟨by simp, fun h => hmod (Nat.mod_eq_zero_of_dvd h)⟩

theorem geom_eq_sum (p e : ℕ) : geom p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    have h1 : geom p (e + 1) = p * geom p e + 1 := rfl
    have h2 : ∑ i ∈ Finset.range (e + 1 + 1), p ^ i
        = 1 + p * ∑ i ∈ Finset.range (e + 1), p ^ i := by
      rw [Finset.sum_range_succ']
      simp [Finset.mul_sum, pow_succ', add_comm]
    rw [h1, ih, h2]
    ring

/-! ## Soundness of `tauSigmaF` -/

private theorem succ_le_two_pow : ∀ fuel : ℕ, 1 ≤ fuel → fuel + 1 ≤ 2 ^ fuel := by
  intro fuel
  induction fuel with
  | zero => intro h; omega
  | succ fuel ih =>
    intro _
    rcases Nat.eq_zero_or_pos fuel with rfl | hf
    · norm_num
    · have := ih hf
      rw [pow_succ]
      omega

theorem tauSigmaF_correct :
    ∀ (fuel n : ℕ), n ≤ fuel → 0 < n →
      tauSigmaF fuel n = (σ 0 n, σ 1 n) := by
  intro fuel
  induction fuel with
  | zero => intro n hle hn; omega
  | succ fuel ih =>
    intro n hle hn
    simp only [tauSigmaF]
    by_cases hn1 : n ≤ 1
    · rw [ite_eq_left hn1]
      interval_cases n
      simp
    · rw [ite_eq_right hn1]
      have hn2 : 2 ≤ n := by omega
      set p := minFacC n with hp_def
      have hp : p.Prime := minFacC_prime hn2
      have hfuel1 : 1 ≤ fuel := by omega
      obtain ⟨h_eq, h_not⟩ := strip_spec fuel p n hp.two_le hn
        (le_trans hle (succ_le_two_pow fuel hfuel1))
      set e := (strip fuel p n).1 with he_def
      set m := (strip fuel p n).2 with hm_def
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at h_eq; omega
        · exact h
      have hm_le : m ≤ fuel := by
        have h1 : m ≤ n / 2 := by
          have he1 : 1 ≤ e := by
            rcases Nat.eq_zero_or_pos e with h | h
            · rw [h, pow_zero, one_mul] at h_eq
              have : p ∣ n := by
                rw [minFacC_eq_minFac hn2] at hp_def
                rw [hp_def]
                exact Nat.minFac_dvd n
              rw [h_eq] at this
              exact absurd this h_not
            · exact h
          have h2 : p ^ e * m ≥ 2 * m := by
            apply Nat.mul_le_mul_right
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
          have h3 : 2 * m ≤ n := by rw [h_eq]; exact h2
          have h4 : m + m ≤ fuel + 1 := le_trans (by rw [← two_mul]; exact h3) hle
          omega
        omega
      rw [ih m hm_le hm_pos]
      have hcop : Nat.Coprime (p ^ e) m :=
        (hp.coprime_pow_of_not_dvd h_not).symm
      have hσ0 : σ 0 n = (e + 1) * σ 0 m := by
        conv_lhs => rw [h_eq]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
          sigma_zero_apply_prime_pow hp]
      have hσ1 : σ 1 n = geom p e * σ 1 m := by
        conv_lhs => rw [h_eq]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
          sigma_one_apply_prime_pow hp, geom_eq_sum]
      rw [hσ0, hσ1]

theorem tauC_eq {n : ℕ} (hn : 0 < n) : tauC n = σ 0 n := by
  unfold tauC
  rw [tauSigmaF_correct (n + 1) n (by omega) hn]

theorem sigmaC_eq {n : ℕ} (hn : 0 < n) : sigmaC n = σ 1 n := by
  unfold sigmaC
  rw [tauSigmaF_correct (n + 1) n (by omega) hn]

theorem fC_eq_f {n : ℕ} (hn : 0 < n) : fC n = f n := by
  unfold fC f tau sig
  rw [tauSigmaF_correct (n + 1) n (by omega) hn]
  simp only []
  rw [tauC_eq (sigma_pos 1 n (by omega)), sigmaC_eq (sigma_pos 0 n (by omega))]

/-! ## Soundness of the checkers -/

theorem checkLoop_sound :
    ∀ (k a : ℕ), checkLoop k a = true → ∀ n, a ≤ n → n < a + k → fC n < n := by
  intro k
  induction k with
  | zero => intro a _ n h1 h2; omega
  | succ k ih =>
    intro a h n h1 h2
    simp only [checkLoop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact of_decide_eq_true h.1
    · exact ih (a + 1) h.2 n (by omega) (by omega)

theorem checkOrbits_sound (h : checkOrbits = true) :
    ∀ n, 1 ≤ n → n ≤ 40000 → fC^[30] n ∈ cycleList := by
  intro n hn1 hn2
  unfold checkOrbits at h
  rw [List.all_eq_true] at h
  have := h (n - 1) (by simp; omega)
  rw [show n - 1 + 1 = n by omega] at this
  exact List.contains_iff_mem.mp this

theorem f_pos {n : ℕ} (hn : 0 < n) : 0 < f n := by
  unfold f tau sig
  exact Nat.mul_pos (sigma_pos 0 _ (Nat.pos_iff_ne_zero.mp (sigma_pos 1 n (by omega))))
    (sigma_pos 1 _ (Nat.pos_iff_ne_zero.mp (sigma_pos 0 n (by omega))))

theorem iterate_fC_eq_f : ∀ (k n : ℕ), 0 < n → fC^[k] n = f^[k] n := by
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hn
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fC_eq_f hn]
    exact ih (f n) (f_pos hn)

end A336687
