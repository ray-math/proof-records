import ProofLab.GeGrowth.Growth
import ProofLab.GeGrowth.Extraction
import ProofLab.GeGrowth.Label

/-! # One exponential tolerance pays for both tuple encodings

The catalogue cost C and the number of histograms have fixed polynomial
cost. Once the rank is large, a single choice of ε works for the anchor
and for every one-element exchange, uniformly in K, r and m.
-/

namespace ProofLab.GeGrowth

open Filter Real

private theorem log_nat_upper {t n : ℕ} (ht : t ≤ n) :
    0 ≤ log (t : ℝ) ∧ log (t : ℝ) ≤ log ((n : ℝ)+1) := by
  have hn : 0 ≤ log ((n : ℝ)+1) := log_nonneg (by simp)
  by_cases he : t = 0
  · simpa [he] using hn
  have h1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have h2 : (t : ℝ) ≤ n := by exact_mod_cast ht
  exact ⟨log_nonneg h1, log_le_log (by linarith) (by linarith)⟩

/-- The two logarithmic inequalities needed for the readings of a common type. -/
theorem counting_threshold (C L d : ℕ) (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ K r m : ℕ,
      0 < K → log K ≤ n * (log 2 + ε) →
      L < r → n * (log 2 - ε) ≤ log ((r-L : ℕ) : ℝ) →
      0 < m → (r-L)^d ≤ m * ((n+1)^(2^L)) * C →
      (n:ℝ) * ((d:ℝ) * log 2) + log 1 + log 1 ≤ log m + n*δ ∧
      (n:ℝ) * (((d-1:ℕ):ℝ)*log 2) + log ((L^d:ℕ):ℝ) + log K ≤ log m + n*δ := by
  let ε := δ / ((d : ℝ) + 2)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp (log_polynomial_cost (2^L + 1 + d) he)
  refine ⟨ε, he, T + C + L + 1, by omega, ?_⟩
  intro n hn K r m _ hK hr hlow hm hcard
  have hp : 0 < r-L := by omega
  have hc : 0 < C := by
    by_contra! h
    rw [show C = 0 by omega, Nat.mul_zero] at hcard
    exact (Nat.pow_pos hp).not_ge hcard
  have hcard' : ((r-L : ℕ) : ℝ)^d ≤
      (m:ℝ) * ((n:ℝ)+1)^(2^L) * (C:ℝ) := by exact_mod_cast hcard
  have hlog := log_le_log (by positivity) hcard'
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hpoly := hT n (by omega)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hpoly
  have hC := (log_nat_upper (t := C) (n := n) (by omega)).2
  obtain ⟨hL0,hL⟩ := log_nat_upper (t := L) (n := n) (by omega)
  have hL' := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (d:ℝ))
  have hLpos := mul_nonneg (by positivity : 0 ≤ (d:ℝ)) hL0
  have hl := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (d:ℝ))
  have hε : (n : ℝ) * ((d:ℝ)+2) * ε = n * δ := by
    unfold ε
    field_simp
  constructor
  · rw [log_one]
    have hnε : 0 ≤ (n : ℝ) * ε := by positivity
    linarith only [hlog, hpoly, hC, hL', hLpos, hl, hε, hnε]
  · rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_pow, Real.log_pow]
    linarith only [hlog, hpoly, hC, hL', hl, hε, hK]

end ProofLab.GeGrowth
