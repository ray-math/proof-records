import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the two frequencies in a fixed set of positions

Tilt one letter up and one down. The total weight of the ambient word space
stays unchanged. A common type of full exponential rate has zero limiting bias.
-/

namespace ProofLab.GeGrowth

open Finset Real Filter Topology
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Occurrences of a letter in marked coordinates. -/
def hits (tag : Fin n → Bool) (w : Fin n → A) (a : A) : ℕ :=
  #{i | tag i = true ∧ w i = a}

private def tilt (a b : A) (t : ℝ) (z : Bool) (x : A) : ℝ :=
  1 + (if z = true ∧ x = a then t else 0) - (if z = true ∧ x = b then t else 0)

private lemma tilt_total (a b : A) (t : ℝ) (tag : Fin n → Bool) :
    ∑ w : Fin n → A, ∏ i, tilt a b t (tag i) (w i) = (Fintype.card A : ℝ)^n := by
  rw [← Fintype.prod_sum (fun i x => tilt a b t (tag i) x)]
  have aux (i : Fin n) : ∑ x, tilt a b t (tag i) x = (Fintype.card A : ℝ) := by
    cases h : tag i <;> simp [tilt, sum_sub_distrib, sum_add_distrib]
  simp [aux]

omit [Fintype A] in
private lemma tilt_pos (a b : A) {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) (z : Bool) (x : A) :
    0 < tilt a b t z x := by
  unfold tilt
  split_ifs <;> linarith [ht.1, ht.2]

omit [Fintype A] in
private lemma tilt_log {a b : A} (hab : a ≠ b) {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1)
    (tag : Fin n → Bool) (w : Fin n → A) :
    log (∏ i, tilt a b t (tag i) (w i)) =
      hits tag w a * log (1 + t) + hits tag w b * log (1 - t) := by
  rw [Real.log_prod (fun i _ => (tilt_pos a b ht (tag i) (w i)).ne')]
  unfold hits
  rw [← sum_boole, ← sum_boole, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold tilt
  split_ifs with h k
  · exact (hab (h.2.symm.trans k.2)).elim
  all_goals simp

/-- The two occurrence counts can be specified separately in every tag class. -/
theorem frequency_count {a b : A} (hab : a ≠ b) {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1)
    (tag : Fin n → Bool) (W : Finset (Fin n → A)) (hne : W.Nonempty)
    (u v : ℕ) (h : ∀ w ∈ W, hits tag w a = u ∧ hits tag w b = v) :
    log W.card + (u * log (1 + t) + v * log (1 - t)) ≤ n * log (Fintype.card A) := by
  let K := (u : ℝ) * log (1 + t) + v * log (1 - t)
  let f (w : Fin n → A) := ∏ i, tilt a b t (tag i) (w i)
  have hp (w) : 0 < f w := prod_pos fun i _ => tilt_pos a b ht _ _
  have hw (w) (hw : w ∈ W) : f w = exp K := by
    rw [← Real.exp_log (hp w)]
    congr 1
    simp only [f, tilt_log hab ht, (h w hw).1, (h w hw).2, K]
  have hb : (W.card : ℝ) * exp K ≤ (Fintype.card A : ℝ)^n := calc
    _ = ∑ _w ∈ W, exp K := by simp
    _ = ∑ w ∈ W, f w := sum_congr rfl (fun w h' => (hw w h').symm)
    _ ≤ ∑ w, f w := sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun w _ _ => (hp w).le)
    _ = _ := tilt_total a b t tag
  have hW : (0 : ℝ) < W.card := by exact_mod_cast hne.card_pos
  have hh := Real.log_le_log (mul_pos hW (Real.exp_pos K)) hb
  rw [Real.log_mul hW.ne' (Real.exp_pos K).ne', Real.log_exp, Real.log_pow] at hh
  exact hh

theorem equal_of_tilt {p q : ℝ}
    (bound : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, p * log (1 + t) + q * log (1 - t) ≤ 0) :
    p = q := by
  have hm : IsLocalMax (fun t : ℝ => p * log (1 + t) + q * log (1 - t)) 0 := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)]
      with t ht
    simpa using bound t ht
  have h1 := ((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num)
  have h2 := ((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num)
  have hz := hm.hasDerivAt_eq_zero ((h1.const_mul p).add (h2.const_mul q))
  norm_num at hz
  linarith


/-- Two letters of a common conditional type have equal limiting frequency
when the logarithmic shortfall per coordinate vanishes. -/
theorem frequency_limit {a b : A} {length u v : ℕ → ℕ} {p q : ℝ}
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (hu : Tendsto (fun k => (u k : ℝ) / length k) atTop (𝓝 p))
    (hv : Tendsto (fun k => (v k : ℝ) / length k) atTop (𝓝 q))
    (hl : ∀ k, 0 < length k)
    (codes : ∀ k, ∃ (tag : Fin (length k) → Bool) (W : Finset (Fin (length k) → A)),
      W.Nonempty ∧
      (length k : ℝ) * log (Fintype.card A) ≤ log W.card + length k * err k ∧
      ∀ w ∈ W, hits tag w a = u k ∧ hits tag w b = v k) :
    p = q := by
  by_cases hab : a = b
  · apply tendsto_nhds_unique hu
    apply hv.congr'
    filter_upwards with k
    obtain ⟨_, _, ⟨w, hw⟩, _, h⟩ := codes k
    rw [← (h w hw).1, ← (h w hw).2, hab]
  apply equal_of_tilt
  intro t ht
  refine le_of_tendsto_of_tendsto
    ((hu.mul_const (log (1 + t))).add (hv.mul_const (log (1 - t)))) he ?_
  filter_upwards with k
  obtain ⟨tag, W, hw, hb, h⟩ := codes k
  have hcount := frequency_count hab ht tag W hw (u k) (v k) h
  have hk : (0 : ℝ) < length k := by exact_mod_cast hl k
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hk, mul_comm (err k)]
  linarith

omit [Fintype A] in
/-- Choose a single incoming point from a common type. The bound R pays
for the recovery of the original tuple from the new basis. -/
theorem fixed_fiber {X K : Type} [Fintype X] [Nonempty X] [Fintype K] [DecidableEq K]
    (key : X → K) (word : X → Fin n → A) (R : ℕ)
    (recover : ∀ y w, #{x | key x = y ∧ word x = w} ≤ R) :
    ∃ (y : K) (W : Finset (Fin n → A)), W.Nonempty ∧
      Fintype.card X ≤ R * W.card * Fintype.card K ∧
      ∀ w ∈ W, ∃ x, key x = y ∧ word x = w := by
  classical
  let f (y : K) := univ.filter fun x => key x = y
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y, _, hy⟩ := exists_max_image (univ : Finset K) (fun y => (f y).card)
    ⟨key x₀, mem_univ _⟩
  have hx : (f y).Nonempty := by
    have h : x₀ ∈ f (key x₀) := by simp [f]
    exact card_pos.mp ((card_pos.mpr ⟨_, h⟩).trans_le (hy _ (mem_univ _)))
  refine ⟨y, (f y).image word, hx.image word, ?_, ?_⟩
  · have hk : Fintype.card X ≤ (f y).card * Fintype.card K := by
      simpa only [card_univ] using (card_le_mul_card_image_of_maps_to
        (s := univ) (f := key) (t := univ) (fun _ _ => mem_univ _) (f y).card hy)
    apply hk.trans
    apply Nat.mul_le_mul_right
    apply card_le_mul_card_image_of_maps_to (f := word) (fun x hx => mem_image_of_mem _ hx)
    intro w _
    simpa only [f, filter_filter] using recover y w
  · intro w hw
    obtain ⟨x, hx', he⟩ := mem_image.mp hw
    exact ⟨x, (mem_filter.mp hx').2, he⟩

end
end ProofLab.GeGrowth
