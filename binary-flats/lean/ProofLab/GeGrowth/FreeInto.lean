import ProofLab.GeGrowth.Model

/-! # Realizing a free flat on its canonical finite labels -/

namespace ProofLab.GeGrowth.Raw

open Finset

/-- A matroid of full rank on the same number of points embeds onto any
independent flat of that size. -/
theorem free_into_of_rank (x y : Raw) (X : Finset (Fin y.size))
    (hr : x.rank = X.card) (hs : x.size = X.card)
    (hX : y.mat.Indep (X : Set _)) (hcl : y.mat.closure (X : Set _) = (X : Set _)) :
    ∃ f, x.Emb y f := by
  obtain ⟨B,hB⟩ := x.mat.exists_isBase
  have he : B = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
    rw [Set.ncard_univ, Nat.card_fin, ← x.rank_eq hB, hr, hs]
  have hbase : x.mat.Indep Set.univ := he ▸ hB.indep
  let e : Fin x.size ≃ ↥X :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans hs.symm)).symm
  let f : Fin x.size → Fin y.size := Subtype.val ∘ e
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hm : Set.range f = (X : Set _) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro h
      exact ⟨e.symm ⟨v,h⟩,by simp [f]⟩
  refine ⟨f, Emb.of_range hf ?_ (by rwa [hm])⟩
  intro I
  exact iff_of_true (hbase.subset (Set.subset_univ I))
    (hX.subset ((Set.image_subset_range f I).trans hm.subset))

/-- In particular, the model free matroid embeds onto an independent flat. -/
theorem free_into (y : Raw) (X : Finset (Fin y.size))
    (hX : y.mat.Indep (X : Set _)) (hcl : y.mat.closure (X : Set _) = (X : Set _)) :
    ∃ f, (model .free X.card).Emb y f :=
  free_into_of_rank _ y X (model_rank .free X.card) (free_size X.card) hX hcl

end ProofLab.GeGrowth.Raw
