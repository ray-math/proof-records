import ProofLab.GeGrowth.Model

/-! # All flats of a standard model are standard

Pull back the ambient binary columns to an ordered basis of the flat.
Every nonempty basis sum occurs in projective space. In affine space, the
coordinate sum of the vector is one exactly for an odd number of terms.
-/

namespace ProofLab.GeGrowth.Raw
open Finset
noncomputable section

variable {x : Raw} {s : Shape} {k : ℕ}

theorem to_model (e : Fin x.size ≃ ↥(shapeWords s k))
    (he : ∀ I, x.mat.Indep I ↔ (standard s k).Indep (e '' I)) :
    ∃ g, x.Emb (model s k) g := by
  let r := e.trans (modelEquiv s k).symm
  refine ⟨r, Emb.of_bijective_indep r.bijective (fun I => ?_)⟩
  rw [model_indep_iff,Set.image_image]
  simpa only [r,Equiv.trans_apply,Equiv.apply_symm_apply] using he I

theorem free_of_indep (hi : x.mat.Indep Set.univ) : ∃ g, x.Emb (model .free x.rank) g := by
  have hb := hi.isBase_of_maximal (fun _ _ h => Set.Subset.antisymm h (Set.subset_univ _))
  have hr := x.rank_eq hb
  rw [Set.ncard_univ, Nat.card_fin] at hr
  let e : Fin x.size ≃ Fin (model .free x.rank).size :=
    finCongr (hr.symm.trans (free_size x.rank).symm)
  exact ⟨e, Emb.of_bijective_indep e.bijective
    (fun I => iff_of_true (hi.subset (Set.subset_univ _)) (free_indep _ _))⟩

theorem small (x : Raw) (hr : x.rank ≤ 1) : ∃ g, x.Emb (model .free x.rank) g := by
  classical
  apply free_of_indep
  by_contra hn
  have hg : Set.univ ⊆ x.mat.E := by rw [x.ground]
  obtain ⟨C,_,hc⟩ := (Matroid.dep_iff_superset_isCircuit hg).mp ⟨hn,hg⟩
  obtain ⟨i,hi⟩ := hc.nonempty
  have hc3 : 3 ≤ C.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact x.simple C.toFinset (by simpa using hc)
  obtain ⟨B,hb,hsub⟩ := (hc.sdiff_singleton_indep hi).exists_isBase_superset
  have h := Set.ncard_le_ncard hsub
  rw [Set.ncard_sdiff_singleton_of_mem hi, ← x.rank_eq hb] at h
  omega

private theorem ordered_base (x : Raw) :
    ∃ a : Fin x.rank → Fin x.size, Function.Injective a ∧ x.mat.IsBase (Set.range a) := by
  classical
  obtain ⟨A,hA⟩ := x.mat.exists_isBase
  have hc : Fintype.card ↥A = x.rank := by
    rw [x.rank_eq hA, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_⟩
  rw [e.surjective.range_comp]
  simpa using hA

private def bits (w : Fin k → ZMod 2) := univ.filter fun i => w i = 1

private theorem bits_id (t : ↥(shapeWords s k)) : bits (stdCol s k t) = t.val := by
  ext i
  simp [bits,stdCol]

private theorem occurs_iff (w : Fin k → ZMod 2) :
    (∃ z, column s k z = w) ↔ bits w ∈ shapeWords s k := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [column,Function.comp_apply,bits_id]
    exact (modelEquiv s k z).property
  intro ht
  refine ⟨(modelEquiv s k).symm ⟨bits w,ht⟩, ?_⟩
  rw [column,Function.comp_apply,Equiv.apply_symm_apply]
  funext i
  have hbit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hbit (w i) with h | h <;> simp [stdCol,bits,h]

private theorem bits_parity (w : Fin k → ZMod 2) :
    Odd (bits w).card ↔ ∑ i, w i = 1 := by
  have he : ∑ i, w i = ((bits w).card : ZMod 2) := by
    calc
      _ = ∑ i ∈ bits w, (1 : ZMod 2) := by
        rw [bits,sum_filter]
        apply sum_congr rfl
        intro i _
        have hbit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
        rcases hbit (w i) with h | h <;> simp [h]
      _ = _ := by simp
  rw [he,Nat.odd_iff,← (ZMod.val_injective 2).eq_iff,ZMod.val_natCast]
  rfl

private theorem affine_one (i : Fin (model .affine k).size) :
    ∑ j, column .affine k i j = 1 := by
  rw [← bits_parity, column, Function.comp_apply, bits_id]
  exact (mem_filter.mp (modelEquiv .affine k i).property).2

variable {f : Fin x.size → Fin (model s k).size} {a : Fin x.rank → Fin x.size}

/-- If a sum of basis columns occurs in the ambient geometry it already lies
in the flat. -/
private theorem flat_sum (hf : x.Emb (model s k) f) (ha : x.mat.IsBase (Set.range a))
    (t : Finset (Fin x.rank)) :
    (∃ y, column s k (f y) = ∑ i ∈ t, column s k (f (a i))) ↔
      bits (∑ i ∈ t, column s k (f (a i))) ∈ shapeWords s k := by
  rw [← occurs_iff]
  refine ⟨fun ⟨y,hy⟩ => ⟨f y,hy⟩, ?_⟩
  rintro ⟨z,hz⟩
  suffices h : z ∈ Set.range f by
    obtain ⟨y,rfl⟩ := h
    exact ⟨y,hz⟩
  rw [hf.range_of_base ha]
  have hi := (hf.indep _).mp ha.indep
  by_contra hn
  have hout : z ∉ f '' Set.range a :=
    fun h => hn ((model s k).mat.subset_closure _ hi.subset_ground h)
  have he := (hi.insert_indep_iff_of_notMem hout).mpr
    ⟨by rw [(model s k).ground]; trivial,hn⟩
  apply ((model_columns _ _ _).mp he).notMem_span (Set.mem_insert _ _)
  rw [hz]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.subset_span (Set.mem_image_of_mem _
    (Set.subset_sdiff_singleton (Set.subset_insert _ _) hout
      (Set.mem_image_of_mem f (Set.mem_range_self i))))

private theorem basis_sum_ne_zero (hf : x.Emb (model s k) f) (ha : x.mat.IsBase (Set.range a))
    (hinj : Function.Injective a) (t : Finset (Fin x.rank)) (ht : t.Nonempty) :
    (∑ i ∈ t, column s k (f (a i))) ≠ 0 := by
  have hi := (model_columns _ _ _).mp ((hf.indep _).mp ha.indep)
  rw [← Set.range_comp, linearIndepOn_range_iff (hf.inj.comp hinj)] at hi
  intro hn
  obtain ⟨i,hi'⟩ := ht
  exact one_ne_zero (linearIndependent_iff'.mp hi t (fun _ => 1)
    (by simpa only [one_smul,Function.comp_apply] using hn) i hi')

private theorem projective_words {f : Fin x.size → Fin (model .projective k).size}
    (hf : x.Emb (model .projective k) f)
    (ha : x.mat.IsBase (Set.range a)) (hinj : Function.Injective a)
    (t : Finset (Fin x.rank)) (ht : t.Nonempty) :
    bits (∑ i ∈ t, column .projective k (f (a i))) ∈ shapeWords .projective k ↔
      t ∈ shapeWords .projective x.rank := by
  simp only [shapeWords,mem_filter,mem_univ,ht,true_and,iff_true]
  by_contra hn
  apply basis_sum_ne_zero hf ha hinj t ht
  funext j
  have hbit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  apply (hbit _).resolve_right
  intro he
  exact hn ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩

private theorem affine_words {f : Fin x.size → Fin (model .affine k).size}
    (a : Fin x.rank → Fin x.size) (t : Finset (Fin x.rank)) :
    bits (∑ i ∈ t, column .affine k (f (a i))) ∈ shapeWords .affine k ↔
      t ∈ shapeWords .affine x.rank := by
  simp only [shapeWords,mem_filter,mem_univ,true_and,bits_parity]
  simp_rw [Finset.sum_apply]
  rw [sum_comm]
  simp only [affine_one,sum_const, nsmul_eq_mul,mul_one]
  rw [Nat.odd_iff,← (ZMod.val_injective 2).eq_iff,ZMod.val_natCast]
  rfl

/-- The model of rank zero includes the empty flat. -/
theorem model_flat (hf : x.Emb (model s k) f) : ∃ g, x.Emb (model s x.rank) g := by
  by_cases hs : s = .free
  · subst s
    exact free_of_indep ((hf.indep _).mpr (free_indep _ _))
  obtain ⟨a,hinj,ha⟩ := ordered_base x
  let v := column s k ∘ f
  have hv (I) : x.mat.Indep I ↔ LinearIndependent (ZMod 2) (fun i : ↥I => v i.val) := by
    rw [hf.indep,model_columns]
    exact (linearIndependent_equiv (Equiv.Set.image f I hf.inj)).symm
  have hpat (t : Finset (Fin x.rank)) (ht : t.Nonempty) :
      (∃ y, v y = ∑ i ∈ t, v (a i)) ↔ t ∈ shapeWords s x.rank := by
    simp only [v,Function.comp_apply]
    rw [flat_sum hf ha]
    cases s with
    | free => contradiction
    | affine => exact affine_words a t
    | projective => exact projective_words hf ha hinj t ht
  have hv_inj : Function.Injective v :=
    (column_inj s k).comp ((modelEquiv s k).injective.comp hf.inj)
  obtain ⟨e,he⟩ := standard_full_copy x.ground v hv a hinj ha hpat
    (fun _ => column_nz _ _ _) hv_inj
  exact to_model e he

end
end ProofLab.GeGrowth.Raw
