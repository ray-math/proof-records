import ProofLab.GeGrowth.Family
import ProofLab.GeGrowth.Support
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # From a recurring layer of supports to finite extraction windows -/

namespace ProofLab.GeGrowth

open Filter Finset Real

/-- Shifting the chosen layer right by one costs a factor at most n+1. -/
theorem central_choose_cost (n s k : ℕ) (lo : n / 2 ≤ s)
    (hi : s ≤ n / 2 + k) (hs : s ≤ n) :
    2 ^ n ≤ (n+1)^(k+1) * n.choose s := by
  have base : 2 ^ n ≤ (n+1) * n.choose (n/2) := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _i ∈ range (n+1), n.choose (n/2) :=
        sum_le_sum fun i _ => Nat.choose_le_middle i n
      _ = _ := by simp
  induction k generalizing s with
  | zero =>
    have he : s = n / 2 := by omega
    simpa [he] using base
  | succ k ih =>
    by_cases he : s = n / 2
    · rw [he]
      exact base.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    have h1 : n.choose t ≤ (n+1) * n.choose (t+1) := by
      calc
        _ ≤ n.choose t * (n-t) := Nat.le_mul_of_pos_right _ (by omega)
        _ = n.choose (t+1) * (t+1) := (Nat.choose_succ_right_eq n t).symm
        _ ≤ n.choose (t+1) * (n+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.mul_comm _ _
    rw [pow_succ, Nat.mul_assoc]
    exact (ih t (by omega) (by omega) (by omega)).trans (Nat.mul_le_mul_left _ h1)

/-- A fixed polynomial loss costs at most ε n in the natural logarithm. -/
theorem log_polynomial_cost (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ) * log ((n : ℝ) + 1) ≤ n * ε := by
  let c : ℝ := ε / (2 * (k + 1 : ℝ))
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound hc),
    eventually_ge_atTop 1] with n hn hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  rw [id_eq, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), Real.norm_eq_abs] at hn
  have heq : ((k : ℝ)+1)*c*((n : ℝ)*2) = n * ε := by
    unfold c
    field_simp
  calc
    _ ≤ (k : ℝ) * (c * ((n : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (by positivity)
    _ ≤ ((k : ℝ)+1) * (c * ((n : ℝ)*2)) := by
      gcongr
      · linarith
      · linarith
    _ = _ := by rw [← mul_assoc, heq]

/-- A middle layer leaves exponentially many representatives after excluding
a fixed number of points, without using an asymptotic approximation to n!. -/
theorem log_layer_lower (k L : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s r : ℕ, n / 2 ≤ s → s ≤ n / 2 + k → s ≤ n →
      n.choose s ≤ r →
      L < r ∧ (n : ℝ) * (log 2 - ε) ≤ log ((r - L : ℕ) : ℝ) := by
  let δ := min ε (log 2 / 2)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hd : 0 < δ := lt_min he (by linarith)
  have hd' : δ < log 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  filter_upwards [log_polynomial_cost (k+2) hd, eventually_ge_atTop (L+1)] with n hn hL
  intro s r lo hi hs hr
  let t := max 1 (r - L)
  have ht : 1 ≤ t := le_max_left _ _
  have hrt : r ≤ (n+1)*t := by
    have hu := Nat.mul_le_mul_left n ht
    have hv : r - L ≤ t := le_max_right _ _
    rw [Nat.add_mul, one_mul]
    omega
  have hpow : 2 ^ n ≤ (n+1)^(k+2) * t := by
    rw [pow_succ, Nat.mul_assoc]
    exact (central_choose_cost n s k lo hi hs).trans (Nat.mul_le_mul_left _ (hr.trans hrt))
  have hpow' : (2 : ℝ) ^ n ≤ ((n : ℝ)+1)^(k+2) * t := by exact_mod_cast hpow
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hb := Real.log_le_log (by positivity) hpow'
  rw [Real.log_mul (by positivity) ht'.ne', Real.log_pow, Real.log_pow] at hb
  have hlow : (n : ℝ) * (log 2 - δ) ≤ log t := by linarith
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : L < r := by
    by_contra! h
    have hz : t = 1 := by simp [t, Nat.sub_eq_zero_of_le h]
    rw [hz, Nat.cast_one, log_one] at hlow
    exact (mul_pos hpos (sub_pos.mpr hd')).not_ge hlow
  refine ⟨hlt, ?_⟩
  have heq : t = r - L := max_eq_right (by omega)
  rw [← heq]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_left _ _) _) hpos.le) hlow

namespace FlatData

variable {M : Type*} {D : FlatData M} {F : Set M} {supports : M → ℕ}

/-- Here `supports x` counts the largest number of distinct fundamental supports
realized by x, maximizing over the basis. The first component is a global
bound and the second is the structural output of support selection. -/
def SupportSpectrum (D : FlatData M) (supports : M → ℕ) : Prop :=
  (∀ x, supports x ≤ D.size x) ∧
  ∀ F : Set M, D.Closed F → D.UnboundedRank F → (∀ n, (D.slice F n).Finite) →
  ∀ m : ℕ, 2 ≤ m → D.model .free m ∉ F →
  ∃ S : Set ℕ, 1 ∈ S ∧ (∀ s ∈ S, 0 < s) ∧ FiniteSumsProperty S m ∧
    ∀ n, ∃ x ∈ F, D.rank x = n ∧ ∀ s ∈ S, s ≤ n → n.choose s ≤ supports x

/-- A finite-threshold version of the binary extraction lemma. -/
def FiniteExtraction (D : FlatData M) (supports : M → ℕ) : Prop :=
  ∀ L d : ℕ, 2 ≤ d → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
  ∀ x : M, D.rank x = n → (∀ y, D.flat y x → D.rank y = d → D.size y ≤ L) →
    0 < D.size x → log (D.size x) ≤ n * (log 2 + δ) →
    L < supports x → (n : ℝ) * (log 2 - δ) ≤ log ((supports x - L : ℕ) : ℝ) →
    ∃ y, D.flat y x ∧ D.rank y = d ∧ D.binary y

/-- At arbitrarily large ranks satisfying both logarithmic estimates, one and
the same matroid witnesses the two estimates as well as the middle layer. -/
theorem extraction_windows (spectrum : D.SupportSpectrum supports)
    (hc : D.Closed F) (hu : D.UnboundedRank F) (hf : ∀ n, (D.slice F n).Finite)
    (hg : D.SmallRanks F) {m : ℕ} (hm : 2 ≤ m) (hmiss : D.model .free m ∉ F) :
    ∃ k : ℕ, ∀ (L : ℕ) (ε : ℝ), 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      ∃ x ∈ F, D.rank x = n ∧ 0 < D.size x ∧
      log (D.size x) ≤ n * (log 2 + ε) ∧
      L < supports x ∧ (n : ℝ) * (log 2 - ε) ≤ log ((supports x - L : ℕ) : ℝ) ∧
      ∃ s : ℕ, n/2 ≤ s ∧ s ≤ n/2 + k ∧ s ≤ n ∧ n.choose s ≤ supports x := by
  obtain ⟨S, h1, hpos, hsum, hreal⟩ := spectrum.2 F hc hu hf m hm hmiss
  obtain ⟨k, hk⟩ := finiteSums_central h1 hpos hsum
  refine ⟨k, ?_⟩
  intro L ε he N
  obtain ⟨T, hT⟩ := eventually_atTop.mp (log_layer_lower k L he)
  have h2 : 2 < Real.exp (log 2 + ε) := by
    calc
      (2:ℝ) = Real.exp (log 2) := (Real.exp_log (by norm_num)).symm
      _ < _ := Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨n, hn, hg'⟩ := hg _ h2 (N + T + 2 * (k+1))
  obtain ⟨s, hs, hlo, hhi, hs'⟩ := hk n (by omega)
  obtain ⟨x, hx, hr, hsup⟩ := hreal n
  have hchoose := hsup s hs hs'
  obtain ⟨hlt, hlog⟩ := hT n (by omega) s (supports x) hlo hhi hs' hchoose
  have hsize := lt_of_le_of_lt (Nat.zero_le L) (lt_of_lt_of_le hlt (spectrum.1 x))
  refine ⟨n, by omega, x, hx, hr, hsize, ?_, hlt, hlog, s, hlo, hhi, hs', hchoose⟩
  have hbound : D.size x ≤ D.growth F n :=
    le_csSup ((hf n).image D.size).bddAbove ⟨x, ⟨hx, hr⟩, rfl⟩
  have hle : (D.size x : ℝ) ≤ D.growth F n := by exact_mod_cast hbound
  have hb := log_le_log (by positivity) (hle.trans hg'.le)
  rwa [Real.log_pow, Real.log_exp] at hb

/-- The family-level extraction hypothesis follows from the structural
spectrum and the finite rank-d binary-flat criterion. -/
theorem extraction_of_growth (spectrum : D.SupportSpectrum supports)
    (extract : D.FiniteExtraction supports) : D.BinaryExtraction := by
  intro F hc hu hf hg m hm hmiss d
  let r := max 2 d
  let L := D.growth F r
  obtain ⟨δ, hδ, N, hN⟩ := extract L r (le_max_left _ _)
  obtain ⟨k, hk⟩ := extraction_windows spectrum hc hu hf hg hm hmiss
  obtain ⟨n, hn, x, hx, hr, hxpos, hlog, hl, hlow, -⟩ := hk L δ hδ N
  have hb : ∀ y, D.flat y x → D.rank y = r → D.size y ≤ L := by
    intro y hy hrr
    exact le_csSup ((hf r).image D.size).bddAbove ⟨y, ⟨hc hx hy, hrr⟩, rfl⟩
  obtain ⟨y, hy, hyr, hyb⟩ := hN n hn x hr hb hxpos hlog hl hlow
  exact ⟨y, hc hx hy, hyr.symm ▸ le_max_right _ _, hyb⟩

theorem classify_of_growth (spectrum : D.SupportSpectrum supports)
    (extract : D.FiniteExtraction supports) (gk : D.PrimeTwoFlats)
    (h : D.Minimal F) (hr : D.rate F ≤ 2) :
    F = D.family .free ∨ F = D.family .affine ∨ F = D.family .projective :=
  classify (extraction_of_growth spectrum extract) gk h hr

theorem sharp_of_growth (spectrum : D.SupportSpectrum supports)
    (extract : D.FiniteExtraction supports) (gk : D.PrimeTwoFlats)
    (h : D.Minimal F) (hfree : F ≠ D.family .free) :
    1 / 2 ≤ D.ratio F ∧ (D.ratio F = 1 / 2 ↔ F = D.family .affine) :=
  sharp (extraction_of_growth spectrum extract) gk h hfree

end FlatData

end ProofLab.GeGrowth
