import ProofLab.GeGrowth.Matroid
import ProofLab.GeGrowth.Blocks
import ProofLab.GeGrowth.Extraction

/-! # Binary representations and fundamental supports -/

namespace ProofLab.GeGrowth
open Finset

variable {E : Type} [DecidableEq E] [Fintype E] {M : Matroid E}
  {A T X : Finset E} {x : E} {v : E → Finset E → ZMod 2}

def Represents (M : Matroid E) (v : E → Finset E → ZMod 2) : Prop :=
  ∀ S : Finset E, M.Indep (S : Set E) ↔ LinearIndependent (ZMod 2) (fun i : ↥S => v i.val)

private theorem bit_add_self (b : ZMod 2) : b + b = 0 := by
  revert b
  decide

omit [Fintype E] [DecidableEq E] in
private theorem vector_add_self (b : Finset E → ZMod 2) : b + b = 0 :=
  funext fun i => bit_add_self (b i)

omit [Fintype E] [DecidableEq E] in
/-- Over GF(2), every nonzero linear relation is a nonempty subset sum. -/
theorem binary_indep_iff {V : Type} [DecidableEq V] (w : V → Finset E → ZMod 2)
    (S : Finset V) :
    LinearIndependent (ZMod 2) (fun i : ↥S => w i.val) ↔
      ∀ D ⊆ S, D.Nonempty → ∑ i ∈ D, w i ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h D hD hne he
    let g : ↥S → ZMod 2 := fun i => if i.val ∈ D then 1 else 0
    have hg : ∑ i : ↥S, g i • w i.val = 0 := by
      have ht := S.sum_subtype (p := fun j => j ∈ S) (F := inferInstanceAs (Fintype ↥S)) (fun _ => Iff.rfl)
        (fun i => if i ∈ D then w i else 0)
      rw [Finset.sum_ite_mem, inter_eq_right.mpr hD, he] at ht
      simpa [g, ite_smul] using ht.symm
    obtain ⟨i,hi⟩ := hne
    have := h g hg ⟨i,hD hi⟩
    simp [g,hi] at this
  · intro h g hg i
    by_contra hn
    let D := S.attach.filter (fun i => g i ≠ 0)
    have hne : D.Nonempty := ⟨i,mem_filter.mpr ⟨mem_attach _ _,hn⟩⟩
    apply h (D.image Subtype.val) ?_ (hne.image _)
    · rw [Finset.sum_image (Subtype.val_injective.injOn), show D =
          S.attach.filter (fun i => g i ≠ 0) from rfl, Finset.sum_filter]
      refine Eq.trans ?_ hg
      refine Finset.sum_congr (by ext; simp) ?_
      intro j _
      have hbit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases hbit (g j) with hz|hz <;> simp [hz]
    · intro j hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hj
      exact a.property


omit [Fintype E] in
theorem Represents.closure_sum (hv : Represents M v) (hI : M.Indep (A : Set E))
    (hx : x ∈ M.closure (A : Set E)) : ∃ T ⊆ A, v x = ∑ i ∈ T, v i := by
  by_cases hxA : x ∈ A
  · exact ⟨{x},singleton_subset_iff.mpr hxA, by simp⟩
  have hd : ¬ M.Indep (↑(insert x A) : Set E) := by
    rw [coe_insert, hI.insert_indep_iff_of_notMem hxA]
    exact fun he => he.2 hx
  rw [hv, binary_indep_iff] at hd
  push Not at hd
  obtain ⟨D, hD, hne, hzero⟩ := hd
  have hxD : x ∈ D := by
    by_contra ha
    exact (binary_indep_iff _ _).mp ((hv A).mp hI) D
      (fun j hj => (mem_insert.mp (hD hj)).resolve_left (fun e => ha (e ▸ hj))) hne hzero
  refine ⟨D.erase x, fun j hj =>
    (mem_insert.mp (hD (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1, ?_⟩
  apply add_left_cancel (a := v x)
  rw [vector_add_self, ← sum_insert (notMem_erase x D), insert_erase hxD, hzero]

omit [Fintype E] in
theorem Represents.mem_closure_of_sum (hv : Represents M v) (hE : M.E = Set.univ)
    (hI : M.Indep (A : Set E)) (he : v x = ∑ i ∈ A, v i) :
    x ∈ M.closure (A : Set E) := by
  by_cases hx : x ∈ A
  · exact M.subset_closure _ hI.subset_ground hx
  by_contra hn
  have hInd : M.Indep (↑(insert x A) : Set E) := by
    rw [coe_insert, hI.insert_indep_iff_of_notMem hx]
    exact ⟨by rw [hE]; trivial,hn⟩
  apply (binary_indep_iff _ _).mp ((hv _).mp hInd) _ (Subset.refl _) (insert_nonempty _ _)
  rw [sum_insert hx, ← he, vector_add_self]

omit [Fintype E] in
theorem Represents.sum_injective (hv : Represents M v) (hI : M.Indep (A : Set E))
    (hT : T ⊆ A) (hX : X ⊆ A) (he : ∑ i ∈ T, v i = ∑ i ∈ X, v i) : T = X := by
  let g (S : Finset E) (i : ↥A) : ZMod 2 := if i.val ∈ S then 1 else 0
  have hg (S : Finset E) (hs : S ⊆ A) : ∑ i : ↥A, g S i • v i.val = ∑ i ∈ S, v i := by
    have ht := A.sum_subtype (p := fun j => j ∈ A) (F := inferInstanceAs (Fintype ↥A))
      (fun _ => Iff.rfl) (fun i => if i ∈ S then v i else 0)
    rw [Finset.sum_ite_mem, inter_eq_right.mpr hs] at ht
    simpa [g,ite_smul] using ht.symm
  have hsum : ∑ i : ↥A, (g T i - g X i) • v i.val = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hg _ hT, hg _ hX, he, sub_self]
  ext i
  by_cases hi : i ∈ A
  · have hi' := Fintype.linearIndependent_iff.mp ((hv _).mp hI) _ hsum ⟨i,hi⟩
    rw [sub_eq_zero] at hi'
    by_cases h : i ∈ T <;> by_cases h' : i ∈ X <;> simp [g,h,h'] at hi' ⊢
  · exact iff_of_false (fun h => hi (hT h)) (fun h => hi (hX h))

omit [Fintype E] in
/-- The original columns are sums of basis columns on their exact supports. -/
theorem Represents.support_iff (hv : Represents M v) (hE : M.E = Set.univ)
    (hA : M.IsBase (A : Set E)) (hT : T ⊆ A) :
    fSupport M A x = T ↔ v x = ∑ i ∈ T, v i := by
  have hsub : fSupport M A x ⊆ A := fun _ hi => (mem_fSupport.mp hi).1
  have hcl := (fSupport_subset_iff hE hA hsub).mp (Subset.refl _)
  obtain ⟨S,hs,hv'⟩ := hv.closure_sum (hA.indep.subset (coe_subset.mpr hsub)) hcl
  have hSA := hs.trans hsub
  have he : fSupport M A x = S :=
    Finset.Subset.antisymm ((fSupport_subset_iff hE hA hSA).mpr
      (hv.mem_closure_of_sum hE (hA.indep.subset (coe_subset.mpr hSA)) hv')) hs
  rw [he,hv']
  exact ⟨fun h => h ▸ rfl, hv.sum_injective hA.indep hSA hT⟩


/-- A flat with all nonzero or all odd coordinates on a k-point basis.
Here pg = true designates binary projective geometry and pg = false
the affine geometry. The ambient representation is part of the witness. -/
def GeometryFlat (M : Matroid E) (k : ℕ) (pg : Bool) : Prop :=
  ∃ (X : Set E) (v : E → Finset E → ZMod 2) (x : Fin k → E),
    Represents M v ∧ Function.Injective x ∧ M.Indep (Set.range x) ∧
    X = M.closure (Set.range x) ∧ (∀ y ∈ X, v y ≠ 0) ∧ Set.InjOn v X ∧
    (∀ y ∈ X, ∃ t : Finset (Fin k), t.Nonempty ∧ v y = ∑ i ∈ t, v (x i)) ∧
    ∀ t : Finset (Fin k), t.Nonempty →
      ((∃ y ∈ X, v y = ∑ i ∈ t, v (x i)) ↔ pg = true ∨ Odd t.card)

theorem Represents.simple (hv : Represents M v) (hE : M.E = Set.univ)
    (hsimple : ∀ D : Finset E, M.IsCircuit (D : Set E) → 3 ≤ D.card) :
    (∀ x, v x ≠ 0) ∧ Function.Injective v := by
  classical
  have h (S : Finset E) (hs : S.Nonempty) (hcard : S.card < 3) :
      ∑ i ∈ S, v i ≠ 0 := by
    have hind : M.Indep (S : Set E) := by
      by_contra hdep
      obtain ⟨D,hd,hD⟩ := ((Matroid.not_indep_iff
        (show (S : Set E) ⊆ M.E by rw [hE]; exact Set.subset_univ _)).mp hdep).exists_isCircuit_subset
      have := hsimple D.toFinset (by simpa)
      exact (Nat.not_le_of_lt hcard) (this.trans (card_le_card (Set.toFinset_subset.mpr hd)))
    exact (binary_indep_iff _ _).mp ((hv _).mp hind) _ (Subset.refl _) hs
  constructor
  · intro x
    simpa using h {x} (singleton_nonempty _) (by simp)
  · intro x y he
    by_contra hne
    have hh := h {x,y} (insert_nonempty _ _) (by simp [hne])
    rw [sum_insert (by simpa), sum_singleton, he, vector_add_self] at hh
    exact hh rfl


variable {k : ℕ} {pg : Bool}

private theorem scalar_parity (n : ℕ) : (n : ZMod 2) = if Odd n then 1 else 0 := by
  apply ZMod.val_injective
  simp only [ZMod.val_natCast, Nat.odd_iff]
  split_ifs with h
  · simpa
  · rw [ZMod.val_zero]
    omega

/-- Addition of support columns corresponds to symmetric difference. -/
theorem xor_sum (v : E → Finset E → ZMod 2) (B : Fin k → Finset E)
    (t : Finset (Fin k)) :
    ∑ i ∈ t, ∑ e ∈ B i, v e = ∑ e ∈ xorBlock B t, v e := by
  have he (i : Fin k) :
      ∑ e ∈ B i, v e = ∑ e : E, if e ∈ B i then v e else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [he]
  rw [Finset.sum_comm, xorBlock, sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, ← Nat.cast_smul_eq_nsmul (ZMod 2), scalar_parity]
  split_ifs <;> simp

omit [Fintype E] in
private theorem lift_indices (x : Fin k → E) (S : Finset E)
    (hS : S ⊆ univ.image x) : ∃ t : Finset (Fin k), t.image x = S := by
  refine ⟨univ.filter (fun i => x i ∈ S), ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  · intro hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hS hy)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hy⟩,rfl⟩

theorem geometry_of_blocks (hE : M.E = Set.univ) (hA : M.IsBase (A : Set E))
    (hsimple : ∀ D : Finset E, M.IsCircuit (D : Set E) → 3 ≤ D.card)
    (hbin : Binary M) (B : Fin k → Finset E)
    (hb : ∀ t : Finset (Fin k), t.Nonempty →
      (xorBlock B t).Nonempty ∧ xorBlock B t ⊆ A ∧
      ((∃ x, fSupport M A x = xorBlock B t) ↔ pg = true ∨ Odd t.card)) :
    GeometryFlat M k pg := by
  obtain ⟨v,hv⟩ := hbin
  change Represents M v at hv
  obtain ⟨hne,hinj⟩ := hv.simple hE hsimple
  have hsingle (i : Fin k) : ∃ x, v x = ∑ e ∈ B i, v e := by
    obtain ⟨_,hsub,hc⟩ := hb {i} (singleton_nonempty _)
    obtain ⟨x,hx⟩ := hc.mpr (Or.inr (by simp))
    refine ⟨x,?_⟩
    rw [(hv.support_iff hE hA hsub).mp hx, ← xor_sum, sum_singleton]
  choose x hx using hsingle
  have hsum (t : Finset (Fin k)) :
      ∑ i ∈ t, v (x i) = ∑ e ∈ xorBlock B t, v e := by
    simp_rw [hx]
    exact xor_sum _ _ _
  have hgood (t : Finset (Fin k)) (ht : t.Nonempty) : ∑ i ∈ t, v (x i) ≠ 0 := by
    rw [hsum]
    exact (binary_indep_iff _ _).mp ((hv A).mp hA.indep) _ (hb t ht).2.1 (hb t ht).1
  have hxi : Function.Injective x := by
    intro i j heq
    by_contra hne'
    have hh := hgood {i,j} (insert_nonempty _ _)
    rw [sum_insert (by simpa),sum_singleton,heq,vector_add_self] at hh
    exact hh rfl
  let S := Finset.univ.image x
  have hs : (S : Set E) = Set.range x := by simp [S]
  have hind : M.Indep (S : Set E) := by
    rw [hv, binary_indep_iff]
    intro Y hY hn
    obtain ⟨t,rfl⟩ := lift_indices x Y hY
    rw [Finset.sum_image hxi.injOn]
    exact hgood _ (Finset.Nonempty.of_image hn)
  refine ⟨M.closure (S : Set E),v,x,hv,hxi,hs ▸ hind,by rw [hs],fun y _ => hne y,
    hinj.injOn,?_,?_⟩
  · intro y hy
    obtain ⟨Y,hY,hy'⟩ := hv.closure_sum hind hy
    obtain ⟨t,rfl⟩ := lift_indices x Y hY
    rw [Finset.sum_image hxi.injOn] at hy'
    refine ⟨t, ?_, hy'⟩
    by_contra! ht
    simp [ht,hne y] at hy'
  · intro t ht
    obtain ⟨_,hsub,hc⟩ := hb t ht
    rw [← hc]
    constructor
    · rintro ⟨y,_,hy⟩
      exact ⟨y,(hv.support_iff hE hA hsub).mpr (hy.trans (hsum t))⟩
    · rintro ⟨y,hy⟩
      have he := ((hv.support_iff hE hA hsub).mp hy).trans (hsum t).symm
      refine ⟨y,?_,he⟩
      have htS : t.image x ⊆ S := image_subset_image (subset_univ _)
      apply M.closure_subset_closure (coe_subset.mpr htS)
      exact hv.mem_closure_of_sum hE (hind.subset (coe_subset.mpr htS))
        (by rw [Finset.sum_image hxi.injOn, he])


end ProofLab.GeGrowth
