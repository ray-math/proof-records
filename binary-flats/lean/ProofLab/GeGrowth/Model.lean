import ProofLab.GeGrowth.Raw
import ProofLab.GeGrowth.Standard

/-! # Labelled models and their coordinate bases

The common singleton columns give the rank in all three geometries,
including the empty object in rank zero. -/

namespace ProofLab.GeGrowth
open Finset
noncomputable section

namespace Raw

theorem column_inj (s : Shape) (k : ℕ) : Function.Injective (stdCol s k) := by
  intro t u h
  apply Subtype.ext
  ext i
  have h' := congrFun h i
  by_cases ht : i ∈ t.val <;> by_cases hu : i ∈ u.val <;> simp [stdCol, ht, hu] at *

theorem column_nz (s : Shape) (k : ℕ) (t : ↥(shapeWords s k)) : stdCol s k t ≠ 0 := by
  have h : t.val.Nonempty := by
    by_contra h
    have ht := t.property
    rw [not_nonempty_iff_eq_empty.mp h] at ht
    cases s <;> simp [shapeWords] at ht
  obtain ⟨i,hi⟩ := h
  intro he
  simpa [stdCol,hi] using congrFun he i

theorem standard_simple (s : Shape) (k : ℕ) (C : Finset ↥(shapeWords s k))
    (h : (standard s k).IsCircuit (C : Set _)) : 3 ≤ C.card := by
  by_contra! hc
  have hp : 0 < C.card := card_pos.mpr h.nonempty
  apply h.not_indep
  change LinearIndepOn (ZMod 2) (stdCol s k) (C : Set _)
  rcases (show C.card = 1 ∨ C.card = 2 by omega) with h1 | h2
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    rw [coe_singleton,linearIndepOn_singleton_iff]
    exact column_nz _ _ _
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
  rw [coe_insert,coe_singleton,linearIndepOn_pair_iff _ hxy (column_nz _ _ x)]
  intro c
  have hbit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hbit c with rfl | rfl
  · rw [zero_smul]
    exact (column_nz _ _ _).symm
  rw [one_smul]
  exact fun he => hxy (column_inj _ _ he)

def model (s : Shape) (k : ℕ) : Raw :=
  ofMatroid (standard s k) (standard_ground s k) (standard_simple s k)

def modelEquiv (s : Shape) (k : ℕ) : Fin (model s k).size ≃ ↥(shapeWords s k) :=
  (Fintype.equivFin ↥(shapeWords s k)).symm

theorem model_indep_iff (s : Shape) (k : ℕ) (I : Set (Fin (model s k).size)) :
    (model s k).mat.Indep I ↔ (standard s k).Indep (modelEquiv s k '' I) :=
  ofMatroid_indep _ (standard_ground s k) (standard_simple s k) I

def column (s : Shape) (k : ℕ) : Fin (model s k).size → Fin k → ZMod 2 :=
  stdCol s k ∘ modelEquiv s k

theorem model_columns (s : Shape) (k : ℕ) (I : Set (Fin (model s k).size)) :
    (model s k).mat.Indep I ↔ LinearIndepOn (ZMod 2) (column s k) I := by
  rw [model_indep_iff,standard_indep_iff]
  exact (linearIndependent_equiv (Equiv.Set.image _ I (modelEquiv s k).injective)).symm

private def axis (s : Shape) (k : ℕ) (i : Fin k) : Fin (model s k).size :=
  (modelEquiv s k).symm ⟨{i},by cases s <;> simp [shapeWords]⟩

private theorem axis_coord (s : Shape) (k : ℕ) (i j : Fin k) :
    column s k (axis s k i) j = if j = i then 1 else 0 := by
  simp [column,axis,stdCol]

private theorem axis_inj (s : Shape) (k : ℕ) : Function.Injective (axis s k) := by
  intro i j h
  by_contra hn
  have he := congrArg (fun a => column s k a i) h
  simp [axis_coord,hn] at he

private theorem axis_base (s : Shape) (k : ℕ) :
    (model s k).mat.IsBase (Set.range (axis s k)) := by
  have hi : (model s k).mat.Indep (Set.range (axis s k)) := by
    rw [model_columns,linearIndepOn_range_iff (axis_inj _ _),Fintype.linearIndependent_iff]
    intro g hg j
    simpa [sum_apply,axis_coord,mul_ite] using congrFun hg j
  apply hi.isBase_of_maximal
  intro J hJ hsub
  refine Set.Subset.antisymm hsub ?_
  intro x hx
  by_contra hn
  have he : column s k x = ∑ i ∈ (modelEquiv s k x).val, column s k (axis s k i) := by
    funext j
    rw [Finset.sum_apply j _ (fun i => column s k (axis s k i))]
    simp only [axis_coord]
    simp [column, stdCol]
  apply ((model_columns _ _ _).mp hJ).notMem_span hx
  rw [he]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.subset_span
  exact Set.mem_image_of_mem _ (Set.subset_sdiff_singleton hsub hn (Set.mem_range_self _))

theorem model_rank (s : Shape) (k : ℕ) : (model s k).rank = k := by
  rw [rank_eq _ (axis_base s k),Set.ncard_range_of_injective (axis_inj _ _),Nat.card_fin]

private theorem free_range (k : ℕ) : Set.range (axis .free k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro i
  have h := (modelEquiv .free k i).property
  simp [shapeWords] at h
  obtain ⟨j,hj⟩ := card_eq_one.mp h
  refine ⟨j, (modelEquiv _ _).injective ?_⟩
  rw [axis, Equiv.apply_symm_apply]
  exact Subtype.ext hj.symm

theorem free_indep (k : ℕ) (I : Set (Fin (model .free k).size)) :
    (model .free k).mat.Indep I :=
  (axis_base .free k).indep.subset (by rw [free_range]; exact Set.subset_univ _)

theorem free_size (k : ℕ) : (model .free k).size = k := by
  have h := Set.ncard_range_of_injective (axis_inj .free k)
  rw [free_range,Set.ncard_univ,Nat.card_fin,Nat.card_fin] at h
  exact h

theorem affine_size (n : ℕ) : (model .affine (n+1)).size = 2 ^ n := by
  change Fintype.card ↥(shapeWords .affine (n+1)) = _
  rw [Fintype.card_coe]
  simpa [shapeWords] using simplex_half (univ_nonempty (α := Fin (n+1)))

theorem projective_size (n : ℕ) : (model .projective (n+1)).size = 2 ^ (n+1) - 1 := by
  change Fintype.card ↥(shapeWords .projective (n+1)) = _
  have h : shapeWords .projective (n+1) = univ.erase ∅ := by
    ext t
    simp [shapeWords,ne_empty_iff_nonempty]
  rw [Fintype.card_coe,h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset,Fintype.card_fin]

end Raw
end
end ProofLab.GeGrowth
