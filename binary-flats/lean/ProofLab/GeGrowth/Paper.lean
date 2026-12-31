import ProofLab.GeGrowth.BinaryFlat
import ProofLab.GeGrowth.Standard

/-! # A statement of Lemma 3 in mathlib vocabulary

The theorem statement uses no ProofLab definitions. A support consists of
the coordinates whose deletion leaves a hyperplane missing the point.
The conclusion quantifies over all subsets of the resulting flat.
-/

namespace ProofLab.GeGrowth

open Finset Real

/-- Lemma 3 with the printed exponential bounds. No assumption of
simplicity is needed. Rank d means having a basis of cardinality d. -/
theorem paper_lemma_three (d L : ℕ) (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ (E : Type) [Fintype E]
      (M : Matroid E) (B : Set E), M.E = Set.univ → M.IsBase B →
      (∀ F I : Set E, M.IsFlat F → M.IsBasis I F → I.ncard = d → F.ncard ≤ L) →
      let n := B.ncard
      let r := (Set.range fun x : E => {b ∈ B | x ∉ M.closure (B \ {b})}).ncard
      N ≤ n → L < r →
      (Fintype.card E : ℝ) ≤ 2 ^ n * exp (ε * n) →
      2 ^ n * exp (-ε * n) ≤ (r : ℝ) - L →
      ∃ F I : Set E, M.IsFlat F ∧ M.IsBasis I F ∧ I.ncard = d ∧
        ∃ v : ↥F → Finset ↥F → ZMod 2, ∀ S : Set ↥F,
          M.Indep (Subtype.val '' S) ↔ LinearIndepOn (ZMod 2) v S := by
  classical
  obtain ⟨ε,hε,N,h⟩ := binary_flat L d hd
  refine ⟨ε,hε,N,?_⟩
  intro E _ M B hg hb hsize n r hn hL hu hl
  let A := B.toFinset
  have hA : (A : Set E) = B := Set.coe_toFinset _
  have hc : A.card = n := (Set.ncard_coe_finset A).symm.trans (congrArg Set.ncard hA)
  let g := fSupport M A
  let W := univ.image g
  have hw : W.card = r := by
    have eq : (fun t : Finset E => (t : Set E)) '' (W : Set (Finset E)) =
        Set.range (fun x : E => {b ∈ B | x ∉ M.closure (B \ {b})}) := by
      rw [show W = univ.image g from rfl, coe_image, coe_univ, Set.image_univ, ← Set.range_comp]
      apply congrArg Set.range
      funext x
      ext b
      change b ∈ fSupport M A x ↔ b ∈ B ∧ x ∉ M.closure (B \ {b})
      rw [mem_fSupport, ← mem_coe, hA]
    unfold r
    rw [← eq, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  obtain ⟨R,hR,hinj⟩ := choose_reps (g := g) (U := W)
    (fun _ hx => by obtain ⟨v,_,hv⟩ := mem_image.mp hx; exact ⟨v,hv⟩)
  have hr : R.card = r :=
    (card_image_of_injOn hinj).symm.trans ((congrArg card hR).trans hw)
  have hpos : 0 < Fintype.card E := lt_of_lt_of_le (by omega : 0 < R.card) (card_le_univ R)
  have hupper : log (Fintype.card E) ≤ A.card * (log 2 + ε) := by
    rw [hc, log_le_iff_le_exp (by exact_mod_cast hpos), mul_add, exp_add, exp_natCast_mul,
      exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (n : ℝ) ε]
    exact hu
  have hlower : (A.card : ℝ) * (log 2 - ε) ≤ log ((R.card - L : ℕ) : ℝ) := by
    rw [hr, hc, le_log_iff_exp_le (by exact_mod_cast Nat.sub_pos_of_lt hL),
      Nat.cast_sub hL.le, sub_eq_add_neg (log 2), mul_add, exp_add, exp_natCast_mul,
      exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (n : ℝ) (-ε)]
    exact hl
  obtain ⟨x,hx,hi,v,hv⟩ := h E M A R (by omega) hg (by rwa [hA])
    (fun I hi hd' => hsize _ I (M.isFlat_closure _) hi.isBasis_closure hd')
    hinj hupper (by omega) hlower
  refine ⟨_, _, M.isFlat_closure _, hi.isBasis_closure, ?_, v, fun S => ?_⟩
  · rw [Set.ncard_range_of_injective hx, Nat.card_fin]
  · rw [← Matroid.restrictSubtype_indep_iff]
    exact Represents.set_iff hv S

end ProofLab.GeGrowth
