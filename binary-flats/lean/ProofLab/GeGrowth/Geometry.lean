import ProofLab.GeGrowth.Model

/-! # A geometric flat gives an embedding of the canonical labelled model. -/

namespace ProofLab.GeGrowth.Raw

theorem geometry_into (y : Raw) (k : ℕ) (pg : Bool)
    (h : GeometryFlat y.mat k pg) :
    ∃ f, (model (if pg then .projective else .affine) k).Emb y f := by
  obtain ⟨X,hX,e,he⟩ := h.standard_copy
  let s := if pg then Shape.projective else .affine
  let g : Fin (model s k).size ≃ ↥X := (modelEquiv s k).trans e.symm
  let f : Fin (model s k).size → Fin y.size := Subtype.val ∘ g
  refine ⟨f, Emb.of_range (Subtype.val_injective.comp g.injective) ?_ ?_⟩
  · intro I
    have heq : e ∘ g = modelEquiv s k := funext fun i => e.apply_symm_apply _
    change (model s k).mat.Indep I ↔ y.mat.Indep ((Subtype.val ∘ g) '' I)
    rw [model_indep_iff, Set.image_comp, he, ← Set.image_comp, heq]
  · have hr : Set.range f = X := by
      rw [show f = Subtype.val ∘ g from rfl, Set.range_comp,
        Set.range_eq_univ.mpr g.surjective, Set.image_univ, Subtype.range_val]
    rwa [hr]

end ProofLab.GeGrowth.Raw
