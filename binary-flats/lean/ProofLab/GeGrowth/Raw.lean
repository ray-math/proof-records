import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Map

/-! # Finite simple matroids with labelled ground sets and flat embeddings -/

namespace ProofLab.GeGrowth

open Finset
noncomputable section

/-- A labelled finite simple matroid, before quotienting by relabellings. -/
structure Raw where
  size : ℕ
  mat : Matroid (Fin size)
  ground : mat.E = Set.univ
  simple : ∀ C : Finset (Fin size), mat.IsCircuit (C : Set _) → 3 ≤ C.card

namespace Raw

def rank (x : Raw) : ℕ := (Classical.choose x.mat.exists_isBase).ncard

theorem rank_eq (x : Raw) {B : Set (Fin x.size)} (hB : x.mat.IsBase B) :
    x.rank = B.ncard :=
  (Classical.choose_spec x.mat.exists_isBase).ncard_eq_ncard_of_isBase hB

/-- A relabelling onto a flat. The closure equation includes its equality
at the whole ground set, so no further flatness hypothesis is needed. -/
structure Emb (x y : Raw) (f : Fin x.size → Fin y.size) : Prop where
  inj : Function.Injective f
  indep : ∀ I, x.mat.Indep I ↔ y.mat.Indep (f '' I)
  cl : ∀ I, f '' x.mat.closure I = y.mat.closure (f '' I)

namespace Emb

variable {x y z : Raw} {f : Fin x.size → Fin y.size} {g : Fin y.size → Fin z.size}

theorem refl (x : Raw) : x.Emb x id where
  inj := Function.injective_id
  indep := fun _ => by rw [Set.image_id]
  cl := fun _ => by rw [Set.image_id, Set.image_id]

theorem trans (hf : x.Emb y f) (hg : y.Emb z g) : x.Emb z (g ∘ f) where
  inj := hg.inj.comp hf.inj
  indep := fun I => by rw [hf.indep, hg.indep, Set.image_image]; rfl
  cl := fun I => by
    rw [Function.comp_def, ← Set.image_image g f, ← Set.image_image g f I, hf.cl, hg.cl]

theorem rank_le (hf : x.Emb y f) : x.rank ≤ y.rank := by
  obtain ⟨A,hA⟩ := x.mat.exists_isBase
  obtain ⟨B,hB,h⟩ := ((hf.indep A).mp hA.indep).exists_isBase_superset
  rw [x.rank_eq hA, y.rank_eq hB, ← Set.ncard_image_of_injective A hf.inj]
  exact Set.ncard_le_ncard h

theorem range_of_base (hf : x.Emb y f) {A : Set (Fin x.size)}
    (hA : x.mat.IsBase A) : Set.range f = y.mat.closure (f '' A) := by
  rw [← hf.cl, hA.closure_eq, x.ground, Set.image_univ]

theorem bijective (hf : x.Emb y f) (hr : x.rank = y.rank) : Function.Bijective f := by
  obtain ⟨A,hA⟩ := x.mat.exists_isBase
  obtain ⟨B,hB,h⟩ := ((hf.indep A).mp hA.indep).exists_isBase_superset
  have hAB : f '' A = B := Set.eq_of_subset_of_ncard_le h (by
    rw [Set.ncard_image_of_injective _ hf.inj, ← x.rank_eq hA, ← y.rank_eq hB, hr])
  refine ⟨hf.inj, fun v => show v ∈ Set.range f from ?_⟩
  rw [hf.range_of_base hA, hAB, hB.closure_eq, y.ground]
  trivial

theorem inverse (hf : x.Emb y f) {k : Fin y.size → Fin x.size}
    (h : Function.RightInverse k f) (hk : Function.Injective k) : y.Emb x k where
  inj := hk
  indep := fun I => by
    rw [hf.indep, Set.image_image, show (fun a => f (k a)) = id from funext h, Set.image_id]
  cl := fun I => by
    apply (Set.image_eq_image hf.inj).mp
    rw [hf.cl, Set.image_image, Set.image_image, show (fun a => f (k a)) = id from funext h,
      Set.image_id, Set.image_id]

theorem symm (hf : x.Emb y f) (hr : x.rank = y.rank) :
    y.Emb x (Equiv.ofBijective f (hf.bijective hr)).symm :=
  hf.inverse (Equiv.ofBijective f (hf.bijective hr)).apply_symm_apply
    (Equiv.ofBijective f (hf.bijective hr)).symm.injective


/-- An independence-preserving injection with closed range is a flat embedding. -/
theorem of_closed_indep (hf : Function.Injective f)
    (hcl : y.mat.closure (Set.range f) = Set.range f)
    (hi : ∀ I, x.mat.Indep I ↔ y.mat.Indep (f '' I)) : x.Emb y f := by
  have he : x.mat = y.mat.comap f := by
    apply Matroid.ext_indep
    · rw [x.ground, Matroid.comap_ground_eq, y.ground, Set.preimage_univ]
    · intro I _
      exact (hi I).trans (Matroid.comap_indep_iff_of_injOn hf.injOn).symm
  refine ⟨hf,hi,fun I => ?_⟩
  rw [he, Matroid.comap_closure_eq]
  exact Set.image_preimage_eq_of_subset
    ((y.mat.closure_subset_closure (Set.image_subset_range f I)).trans hcl.subset)

theorem of_range (hf : Function.Injective f)
    (hi : ∀ I, x.mat.Indep I ↔ y.mat.Indep (f '' I))
    (hc : y.mat.closure (Set.range f) = Set.range f) : x.Emb y f :=
  of_closed_indep hf hc hi

theorem of_bijective_indep (hf : Function.Bijective f)
    (hi : ∀ I, x.mat.Indep I ↔ y.mat.Indep (f '' I)) : x.Emb y f := by
  apply of_closed_indep hf.injective _ hi
  rw [Set.range_eq_univ.mpr hf.surjective, ← y.ground, Matroid.closure_ground]

end Emb

variable {E : Type} [Fintype E] (N : Matroid E) (hg : N.E = Set.univ)
  (hs : ∀ C : Finset E, N.IsCircuit (C : Set E) → 3 ≤ C.card)

/-- Pull back along any injection, retaining the original circuit-size bound. -/
abbrev pull {n : ℕ} (f : Fin n → E) (hf : Function.Injective f) : Raw where
  size := n
  mat := N.comap f
  ground := by rw [Matroid.comap_ground_eq, hg, Set.preimage_univ]
  simple := by
    classical
    intro C hC
    have h : N.IsCircuit (↑(C.image f) : Set E) := by
      rw [coe_image, Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
      constructor
      · exact ⟨fun hi => hC.not_indep ((Matroid.comap_indep_iff_of_injOn hf.injOn).mpr hi),
          by rw [hg]; exact Set.subset_univ _⟩
      · rintro _ ⟨a,ha,rfl⟩
        rw [← Set.image_singleton (f := f), ← Set.image_sdiff hf]
        exact (Matroid.comap_indep_iff_of_injOn hf.injOn).mp (hC.sdiff_singleton_indep ha)
    simpa only [card_image_of_injective _ hf] using hs _ h

/-- Choose Fin labels for an arbitrary finite simple matroid. -/
abbrev ofMatroid : Raw :=
  pull N hg hs (Fintype.equivFin E).symm (Fintype.equivFin E).symm.injective

theorem ofMatroid_indep (I : Set (Fin (Fintype.card E))) :
    (ofMatroid N hg hs).mat.Indep I ↔ N.Indep ((Fintype.equivFin E).symm '' I) :=
  Matroid.comap_indep_iff_of_injOn (Fintype.equivFin E).symm.injective.injOn

theorem ofMatroid_cl (I : Set (Fin (Fintype.card E))) :
    (Fintype.equivFin E).symm '' (ofMatroid N hg hs).mat.closure I =
      N.closure ((Fintype.equivFin E).symm '' I) := by
  change _ '' (N.comap _).closure I = _
  rw [Matroid.comap_closure_eq, Set.image_preimage_eq _ (Fintype.equivFin E).symm.surjective]

/-- Relabel the restriction to an arbitrary spanned flat. The independent
set X pulls back to a basis, giving the rank and size separately. -/
theorem restrict (y : Raw) (X : Set (Fin y.size)) (hi : y.mat.Indep X) :
    ∃ x : Raw, x.rank = X.ncard ∧ x.size = (y.mat.closure X).ncard ∧
      ∃ f, x.Emb y f ∧ Set.range f = y.mat.closure X := by
  classical
  let F := y.mat.closure X
  let n := Fintype.card ↥F
  let e : Fin n ≃ ↥F := (Fintype.equivFin ↥F).symm
  let f : Fin n → Fin y.size := Subtype.val ∘ e
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hr : Set.range f = F := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact (e a).property
    · intro h
      refine ⟨e.symm ⟨v,h⟩,?_⟩
      simp [f]
  let x := pull y.mat y.ground y.simple f hf
  have he : x.Emb y f := by
    refine ⟨hf,fun I => Matroid.comap_indep_iff_of_injOn hf.injOn,fun I => ?_⟩
    change f '' (y.mat.comap f).closure I = _
    rw [Matroid.comap_closure_eq]
    apply Set.image_preimage_eq_of_subset
    rw [hr]
    exact Matroid.closure_subset_closure_of_subset_closure
      ((Set.image_subset_range f I).trans hr.subset)
  have hI : f '' (f ⁻¹' X) = X :=
    Set.image_preimage_eq_of_subset (by rw [hr]; exact y.mat.subset_closure _ hi.subset_ground)
  have hB : x.mat.IsBase (f ⁻¹' X) := by
    have hBI : x.mat.Indep (f ⁻¹' X) := (he.indep _).mpr (by rwa [hI])
    refine hBI.isBase_of_spanning ((Matroid.spanning_iff _ _).mpr ⟨?_,hBI.subset_ground⟩)
    apply (Set.image_eq_image hf).mp
    rw [he.cl,hI,x.ground,Set.image_univ,hr]
  refine ⟨x,?_,?_,f,he,hr⟩
  · rw [x.rank_eq hB, ← Set.ncard_image_of_injective _ hf, hI]
  · change Fintype.card ↥F = F.ncard
    rw [Set.ncard_eq_toFinset_card,Set.toFinite_toFinset,Set.toFinset_card]

end Raw
end
end ProofLab.GeGrowth
