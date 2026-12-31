import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Order.LiminfLimsup

/-! # Family-level reduction for the growth question

Use an abstract type of isomorphism classes. The structure below lists
the elementary properties needed from rank, flats, and the three model
families. The two deeper inputs are explicit arguments. The first is the
existence of large binary flats at small lower exponential rate, the
second is the binary instance of Geelen--Kroeker, Theorem 1.2.
-/

namespace ProofLab.GeGrowth

open Filter
open scoped ENNReal

noncomputable section

inductive Shape
  | free
  | affine
  | projective

/-- Data on isomorphism classes. `flat x y` means that x occurs as a flat in y. -/
structure FlatData (M : Type*) where
  rank : M → ℕ
  size : M → ℕ
  flat : M → M → Prop
  binary : M → Prop
  model : Shape → ℕ → M
  refl : ∀ x, flat x x
  trans : ∀ {x y z}, flat x y → flat y z → flat x z
  same_rank : ∀ {x y}, flat x y → rank x = rank y → x = y
  lower : ∀ {n x}, n ≤ rank x → ∃ t, flat t x ∧ rank t = n
  model_rank : ∀ i n, rank (model i n) = n
  model_flat : ∀ {x i n}, flat x (model i n) → x = model i (rank x)
  small : ∀ {x}, rank x ≤ 1 → x = model .free (rank x)
  affine_size : ∀ n, size (model .affine (n+1)) = 2 ^ n
  projective_size : ∀ n, size (model .projective (n+1)) = 2 ^ (n+1) - 1

namespace FlatData

variable {M : Type*} (D : FlatData M)

def Closed (F : Set M) := ∀ ⦃x y⦄, y ∈ F → D.flat x y → x ∈ F

def Minimal (F : Set M) :=
  D.Closed F ∧ F.Infinite ∧ ∀ H : Set M, H ⊂ F → D.Closed H → H.Finite

def slice (F : Set M) (n : ℕ) : Set M := {x ∈ F | D.rank x = n}

def UnboundedRank (F : Set M) := ∀ n, ∃ x ∈ F, n ≤ D.rank x

def family (i : Shape) : Set M := Set.range (D.model i)

/-- On finite nonempty rank slices this supremum is attained. -/
def growth (F : Set M) (n : ℕ) : ℕ := sSup (D.size '' D.slice F n)

/-- Liminfs live in the extended nonnegative reals to include divergent rates. -/
def rate (F : Set M) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ENNReal.ofReal ((D.growth F n : ℝ) ^ (n : ℝ)⁻¹)) atTop

def ratio (F : Set M) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ENNReal.ofReal ((D.growth F n : ℝ) / 2 ^ n)) atTop

variable {D} {F : Set M}

theorem Minimal.mem_of_infinite_subfamily (h : D.Minimal F) {H : Set M}
    (hH : D.Closed H) (hinf : H.Infinite) (hsub : H ⊆ F) : F = H := by
  by_contra he
  exact hinf (h.2.2 H ⟨hsub, fun h' => he (Set.Subset.antisymm h' hsub)⟩ hH)

theorem Minimal.finite_avoiders (h : D.Minimal F) {t : M} (ht : t ∈ F) :
    {x ∈ F | ¬D.flat t x}.Finite := by
  apply h.2.2
  · exact ⟨fun _ hx => hx.1, fun h' => (h' ht).2 (D.refl _)⟩
  · intro x y hy hxy
    exact ⟨h.1 hy.1 hxy, fun htx => hy.2 (D.trans htx hxy)⟩

theorem Minimal.finite_slice (h : D.Minimal F) (n : ℕ) :
    (D.slice F n).Finite := by
  by_cases hh : (D.slice F n).Nonempty
  · obtain ⟨t, ht, hr⟩ := hh
    apply ((h.finite_avoiders ht).insert t).subset
    intro x hx
    by_cases htx : D.flat t x
    · exact Or.inl (D.same_rank htx (hr.trans hx.2.symm)).symm
    · exact Or.inr ⟨hx.1, htx⟩
  · exact (Set.not_nonempty_iff_eq_empty.mp hh).symm ▸ Set.finite_empty

theorem Minimal.unbounded (h : D.Minimal F) : D.UnboundedRank F := by
  intro n
  have hf := (Set.finite_Iio n).biUnion (t := D.slice F) fun k _ => h.finite_slice k
  obtain ⟨x, hx, hn⟩ := h.2.1.exists_notMem_finite hf
  refine ⟨x, hx, le_of_not_gt fun hlt => hn ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨D.rank x, hlt, hx, rfl⟩

theorem Minimal.all_ranks (h : D.Minimal F) (n : ℕ) : (D.slice F n).Nonempty := by
  obtain ⟨x, hx, hr⟩ := h.unbounded n
  obtain ⟨t, ht, hr'⟩ := D.lower hr
  exact ⟨t, h.1 hx ht, hr'⟩

theorem Minimal.growth_spec (h : D.Minimal F) (n : ℕ) :
    (∃ x ∈ D.slice F n, D.size x = D.growth F n) ∧
    ∀ x ∈ D.slice F n, D.size x ≤ D.growth F n := by
  have hb := ((h.finite_slice n).image D.size).bddAbove
  exact ⟨Nat.sSup_mem ((h.all_ranks n).image D.size) hb,
    fun x hx => le_csSup hb ⟨x, hx, rfl⟩⟩

theorem model_lower (D : FlatData M) (i : Shape) {k n : ℕ} (h : k ≤ n) :
    D.flat (D.model i k) (D.model i n) := by
  obtain ⟨x, hx, hr⟩ := D.lower (h.trans_eq (D.model_rank i n).symm)
  rwa [D.model_flat hx, hr] at hx

theorem Minimal.contains_model (h : D.Minimal F) {i : Shape}
    (hi : ∀ n, D.model i n ∈ F) : F = D.family i := by
  apply h.mem_of_infinite_subfamily
  · rintro x y ⟨n, rfl⟩ hx
    exact ⟨D.rank x, (D.model_flat hx).symm⟩
  · exact Set.infinite_range_of_injective
      (Function.LeftInverse.injective (g := D.rank) (D.model_rank i))
  · rintro _ ⟨n, rfl⟩
    exact hi n

theorem growth_family (D : FlatData M) (i : Shape) (n : ℕ) :
    D.growth (D.family i) n = D.size (D.model i n) := by
  have hs : D.slice (D.family i) n = {D.model i n} := by
    ext x
    constructor
    · rintro ⟨⟨k, rfl⟩, hr⟩
      rw [D.model_rank] at hr
      exact congrArg (D.model i) hr
    · rintro (h : x = D.model i n)
      exact h.symm ▸ ⟨⟨n, rfl⟩, D.model_rank i n⟩
  simp [growth, hs]

/-- A subsequence formulation of lower exponential rate at most two. -/
def SmallRanks (D : FlatData M) (F : Set M) : Prop :=
  ∀ b : ℝ, 2 < b → ∀ N : ℕ, ∃ n ≥ N, (D.growth F n : ℝ) < b ^ n

theorem rate_le_two_iff (D : FlatData M) (F : Set M) :
    D.rate F ≤ 2 ↔ D.SmallRanks F := by
  unfold rate
  rw [liminf_le_iff]
  constructor
  · intro h b hb N
    have h2 : 2 < ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hb
    obtain ⟨n, hn, hroot⟩ := frequently_atTop.mp (h _ h2) (N + 1)
    have hne : n ≠ 0 := by omega
    have ht := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < b)).1 hroot
    have hp := pow_lt_pow_left₀ ht (Real.rpow_nonneg (by positivity) _) hne
    rw [Real.rpow_inv_natCast_pow (by positivity) hne] at hp
    exact ⟨n, by omega, hp⟩
  · intro h y hy
    obtain ⟨b, hb, h2, hby⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
    have hlt : (2 : ℝ) < b := by
      by_contra! h'
      exact (not_le.mpr h2) ((ENNReal.ofReal_le_ofReal h').trans_eq (ENNReal.ofReal_ofNat 2))
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n, hn, hp⟩ := h b hlt (N + 1)
    have hroot := Real.rpow_le_rpow (by positivity) hp.le (by positivity : 0 ≤ (n : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast hb (by omega)] at hroot
    exact ⟨n, by omega, (ENNReal.ofReal_le_ofReal hroot).trans_lt hby⟩

/-- Upstream support selection and extraction on arbitrary hereditary families.
The missing rank is expressed by the absence of its free matroid. -/
def BinaryExtraction (D : FlatData M) : Prop :=
  ∀ F : Set M, D.Closed F → D.UnboundedRank F →
    (∀ n, (D.slice F n).Finite) → D.SmallRanks F →
    ∀ m : ℕ, 2 ≤ m → D.model .free m ∉ F →
    ∀ d : ℕ, ∃ x ∈ F, d ≤ D.rank x ∧ D.binary x

/-- The rank-k conclusion of Geelen--Kroeker at the prime 2. -/
def PrimeTwoFlats (D : FlatData M) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ x, D.binary x → N ≤ D.rank x →
    ∃ i : Shape, D.flat (D.model i k) x

theorem missing_free_rank (h : D.Minimal F) (hfree : F ≠ D.family .free) :
    ∃ m : ℕ, 2 ≤ m ∧ D.model .free m ∉ F := by
  by_contra! hn
  apply hfree
  apply h.contains_model
  intro n
  by_cases h2 : 2 ≤ n
  · exact hn n h2
  obtain ⟨x, hx, hr⟩ := h.all_ranks n
  have hx' : x = D.model .free n := (D.small (x := x) (by omega)).trans (by rw [hr])
  exact hx' ▸ hx

/-- An unbounded sequence in the two binary types contains all ranks of one type. -/
theorem contains_binary_type (hc : D.Closed F) {m : ℕ}
    (h : ∀ k ≥ m, D.model .affine k ∈ F ∨ D.model .projective k ∈ F) :
    D.family .affine ⊆ F ∨ D.family .projective ⊆ F := by
  by_cases ha : ∀ k, D.model .affine k ∈ F
  · left
    rintro _ ⟨k, rfl⟩
    exact ha k
  push Not at ha
  obtain ⟨n, hn⟩ := ha
  right
  rintro _ ⟨k, rfl⟩
  rcases h (m+n+k) (by omega) with hm | hm
  · exact (hn (hc hm (D.model_lower _ (by omega)))).elim
  · exact hc hm (D.model_lower _ (by omega))

theorem binary_subfamily (extract : D.BinaryExtraction) (gk : D.PrimeTwoFlats)
    (hc : D.Closed F) (hu : D.UnboundedRank F) (hf : ∀ n, (D.slice F n).Finite)
    (hr : D.rate F ≤ 2) {m : ℕ} (hm : 2 ≤ m) (hmiss : D.model .free m ∉ F) :
    D.family .affine ⊆ F ∨ D.family .projective ⊆ F := by
  apply contains_binary_type (m := m) hc
  intro k hk
  obtain ⟨N, hN⟩ := gk k (hm.trans hk)
  obtain ⟨x, hx, hsize, hb⟩ := extract F hc hu hf ((D.rate_le_two_iff F).mp hr) m hm hmiss N
  obtain ⟨i, hi⟩ := hN x hb hsize
  have hi' := hc hx hi
  cases i with
  | free => exact (hmiss (hc hi' (D.model_lower _ hk))).elim
  | affine => exact Or.inl hi'
  | projective => exact Or.inr hi'

theorem classify (extract : D.BinaryExtraction) (gk : D.PrimeTwoFlats)
    (h : D.Minimal F) (hr : D.rate F ≤ 2) :
    F = D.family .free ∨ F = D.family .affine ∨ F = D.family .projective := by
  by_cases hfree : F = D.family .free
  · exact Or.inl hfree
  obtain ⟨m, hm, hmiss⟩ := missing_free_rank h hfree
  rcases binary_subfamily extract gk h.1 h.unbounded h.finite_slice hr hm hmiss with ha | hp
  · exact Or.inr (Or.inl (h.contains_model fun n => ha ⟨n, rfl⟩))
  · exact Or.inr (Or.inr (h.contains_model fun n => hp ⟨n, rfl⟩))

/-- The supercritical case supplies an eventual exponential gap. -/
theorem eventual_growth_gap (h : 2 < D.rate F) :
    ∃ b : ℝ, 2 < b ∧ ∀ᶠ n : ℕ in atTop, b ^ n ≤ (D.growth F n : ℝ) := by
  have hn := mt (D.rate_le_two_iff F).mpr (not_le.mpr h)
  unfold SmallRanks at hn
  push Not at hn
  obtain ⟨b, hb, N, hN⟩ := hn
  exact ⟨b, hb, eventually_atTop.mpr ⟨N, hN⟩⟩

theorem ratio_supercritical (h : 2 < D.rate F) : D.ratio F = ∞ := by
  obtain ⟨b, hb, hN⟩ := eventual_growth_gap h
  have hlarge : 1 < b / 2 := by linarith
  have ht : Tendsto (fun n => (D.growth F n : ℝ) / 2 ^ n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt hlarge)
    filter_upwards [hN] with n hn
    simp only [div_pow]
    exact div_le_div_of_nonneg_right hn (by positivity)
  exact (ENNReal.tendsto_ofReal_atTop.comp ht).liminf_eq

theorem ratio_affine (D : FlatData M) : D.ratio (D.family .affine) = 1 / 2 := by
  have he : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((D.growth (D.family .affine) n : ℝ) / 2 ^ n) = 1 / 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ k =>
      rw [growth_family, D.affine_size]
      have heq : ((↑(2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k+1)) = 1 / 2 := by
        push_cast
        rw [pow_succ]
        field_simp
      rw [heq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  exact (liminf_congr he).trans (liminf_const _)

theorem ratio_projective (D : FlatData M) : D.ratio (D.family .projective) = 1 := by
  have hlim : Tendsto (fun n => (D.growth (D.family .projective) n : ℝ) / 2 ^ n)
      atTop (nhds 1) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have ht' := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    rw [sub_zero] at ht'
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ k =>
      rw [growth_family, D.projective_size, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
      push_cast
      rw [div_pow, one_pow]
      field_simp
  exact (ENNReal.tendsto_ofReal hlim).liminf_eq.trans ENNReal.ofReal_one

/-- Conditional sharp constant and its full equality case, including
families whose normalized growth has infinite liminf. -/
theorem sharp (extract : D.BinaryExtraction) (gk : D.PrimeTwoFlats)
    (h : D.Minimal F) (hfree : F ≠ D.family .free) :
    1 / 2 ≤ D.ratio F ∧ (D.ratio F = 1 / 2 ↔ F = D.family .affine) := by
  have hhalf : (1 : ℝ≥0∞) / 2 < 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  by_cases ha : F = D.family .affine
  · rw [ha, ratio_affine]
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  have hl : 1 ≤ D.ratio F := by
    by_cases hr : D.rate F ≤ 2
    · have hp := ((classify extract gk h hr).resolve_left hfree).resolve_left ha
      rw [hp, ratio_projective]
    · rw [ratio_supercritical (lt_of_not_ge hr)]
      exact le_top
  exact ⟨hhalf.le.trans hl, iff_of_false (hhalf.trans_le hl).ne' ha⟩

end FlatData
end
end ProofLab.GeGrowth
