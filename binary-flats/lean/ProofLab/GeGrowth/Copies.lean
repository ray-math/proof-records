import Mathlib.Combinatorics.Matroid.Map
import ProofLab.GeGrowth.Label

/-! # Copies of a finite labelled matroid in an ambient matroid

Label the closure of a marked independent tuple using a bijection with
an initial segment of the naturals. The copy does not need a canonical
ordering of the ambient points.
-/

namespace ProofLab.GeGrowth
open Finset

variable {V W : Type} {M : Matroid V} {L d : ℕ} {x : Fin d → V}

private theorem circuit_of_comap {f : W → V} (hf : Function.Injective f)
    {D : Set W} (hD : (M.comap f).IsCircuit D) : M.IsCircuit (f '' D) := by
  refine Matroid.isCircuit_iff_forall_ssubset.mpr ⟨?_, ?_⟩
  · have hd := hD.dep
    rcases Matroid.comap_dep_iff.mp hd with h | h
    · exact h
    · exact (h.2 hf.injOn).elim
  intro S hS
  have hpre : f ⁻¹' S ⊂ D := by
    constructor
    · have h := Set.preimage_mono hS.1 (f := f)
      rwa [Set.preimage_image_eq D hf] at h
    · intro h
      exact hS.2 (Set.image_subset_iff.mpr h)
  have hm := (Matroid.comap_indep_iff.mp (hD.ssubset_indep hpre)).1
  rwa [Set.image_preimage_eq_of_subset (hS.1.trans (Set.image_subset_range _ _))] at hm

variable {T : Label L d}

theorem Label.Copy.range_eq_closure (c : T.Copy M x) :
    Set.range c.f = M.closure (Set.range x) := by
  have heq : c.f ∘ T.mark = x := funext c.at_mark
  have ha : c.f '' (T.anchor : Set (Fin T.h)) = Set.range x := by
    rw [Label.anchor, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp, heq]
  exact (c.span _ c.base).symm.trans (congrArg M.closure ha)

/-- An independent d-tuple with bounded closure gives a copy in the
finite catalogue of labelled flats of point bound L. -/
theorem exists_copy [Fintype V] (hinj : Function.Injective x)
    (hind : M.Indep (Set.range x)) (hsize : (M.closure (Set.range x)).ncard ≤ L) :
    ∃ T : Label L d, Nonempty (T.Copy M x) := by
  classical
  let X := M.closure (Set.range x)
  have hcard : Fintype.card X ≤ L := by
    change Set.ncard X ≤ L at hsize
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hsize
  let h : Fin (L + 1) := ⟨Fintype.card X, Nat.lt_succ_of_le hcard⟩
  let e : Fin h ≃ X := (Fintype.equivFin X).symm
  let f : Fin h → V := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfr : Set.range f = X := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hv
      refine ⟨e.symm ⟨v,hv⟩, ?_⟩
      simp [f]
  have hfe : f ⁻¹' M.E = Set.univ := by
    ext i
    exact iff_of_true (M.closure_subset_ground _ (e i).property) (Set.mem_univ _)
  let mark : Fin d → Fin h := fun j => e.symm
    ⟨x j, M.subset_closure _ hind.subset_ground (Set.mem_range_self j)⟩
  have heq : f ∘ mark = x := by funext j; simp [mark,f]
  let t : Label L d := ⟨h,M.comap f,mark⟩
  have ha : f '' (t.anchor : Set (Fin h)) = Set.range x := by
    change f '' (↑(univ.image mark) : Set (Fin h)) = Set.range x
    rw [coe_image, coe_univ, Set.image_univ, ← Set.range_comp, heq]
  refine ⟨t, ⟨⟨f,hf,hfe,?_,?_,fun j => congrFun heq j,?_,?_,?_⟩⟩⟩
  · change (M.comap f).IsBase _
    rw [Matroid.comap_isBase_iff, hfe, Set.image_univ, hfr, ha]
    exact ⟨hind.isBasis_closure,hf.injOn,Set.subset_univ _⟩
  · intro i j hij
    exact hinj ((congrFun heq i).symm.trans ((congrArg f hij).trans (congrFun heq j)))
  · exact fun _ hD => circuit_of_comap hf hD
  · intro S hS
    have hb := (Matroid.comap_isBase_iff.mp hS).1
    rw [hfe, Set.image_univ, hfr] at hb
    rw [hb.closure_eq_closure,hfr]
    exact M.closure_closure _
  · exact fun S => Matroid.comap_indep_iff_of_injOn hf.injOn


/-- Transport a finite binary representation along a bijection of labels,
including the row indexing in the definition of HasBinaryColumns. -/
theorem binary_relabel (e : W ≃ V) {I : Finset V → Prop} {J : Finset W → Prop}
    (h : ∀ S, J S ↔ I (S.map e.toEmbedding)) (hb : HasBinaryColumns I) :
    HasBinaryColumns J := by
  obtain ⟨v,hv⟩ := hb
  let T := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.finsetCongr
  refine ⟨fun j => T (v (e j)), fun S => ?_⟩
  rw [h, hv]
  let eS : ↥S ≃ ↥(S.map e.toEmbedding) :=
    e.subtypeEquiv (p := fun i => i ∈ S) (q := fun i => i ∈ S.map e.toEmbedding)
      (by intro i; simp)
  let w : ↥S → (Finset V → ZMod 2) := fun i => v (e i.val)
  rw [← linearIndependent_equiv eS]
  change LinearIndependent (ZMod 2) w ↔
    LinearIndependent (ZMod 2) (T.toLinearMap ∘ w)
  exact ⟨fun hl => hl.map' T.toLinearMap (LinearMap.ker_eq_bot.mpr T.injective),
    LinearIndependent.of_comp T.toLinearMap⟩

/-- A representation of the labelled matroid gives one on the actual
restriction to the closure, with its native ground type. -/
theorem Label.Copy.binary_closure (c : T.Copy M x)
    (hb : HasBinaryColumns (fun S : Finset (Fin T.h) => T.N.Indep (S : Set (Fin T.h)))) :
    HasBinaryColumns (fun S : Finset ↥(M.closure (Set.range x)) =>
      (M.restrictSubtype (M.closure (Set.range x))).Indep
        (S : Set ↥(M.closure (Set.range x)))) := by
  rw [← c.range_eq_closure]
  let e := Equiv.ofInjective c.f c.inj
  refine binary_relabel e.symm (fun S => ?_) hb
  rw [c.indep, Matroid.restrictSubtype_indep_iff, coe_map, Set.image_image]
  have heq : (fun i => c.f (e.symm.toEmbedding i)) = Subtype.val := by
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply i)
  rw [heq]

end ProofLab.GeGrowth
