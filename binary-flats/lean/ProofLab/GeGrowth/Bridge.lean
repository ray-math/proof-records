import Reference015
import ProofLab.GeGrowth.Final

/-! # Comparing the paper-based specification to the quotient development

The reference uses labelled objects and sets of labels. The proof uses
isomorphism classes. The preimage under `cls` identifies the two families.
-/

namespace ProofLab.GeGrowth.Check

open Reference015 IsoType
noncomputable section

abbrev raw (A : Object) : Raw where
  size := A.n
  mat := A.M
  ground := A.ground
  simple C hc := by simpa using A.simple _ hc

def obj (x : Raw) : Object where
  n := x.size
  M := x.mat
  ground := x.ground
  simple C hc := by
    classical
    have h := x.simple C.toFinset (by simpa)
    simpa [Set.ncard_eq_toFinset_card'] using h

def cls (A : Object) := ofRaw (raw A)

theorem onto : Function.Surjective cls :=
  fun x => ⟨obj x.rep, ofRaw_rep x⟩

theorem iso (A B : Object) : Iso A B ↔ cls A = cls B :=
  Raw.Same.iff_iso.symm.trans (eq_iff (raw A) (raw B)).symm

theorem flat (A B : Object) : FlatCopy A B ↔ data.flat (cls A) (cls B) := by
  have h : FlatCopy A B ↔ (raw A).Below (raw B) := by
    constructor
    · rintro ⟨e, hf, hi⟩
      exact ⟨e, Raw.Emb.of_range e.injective hi hf.closure⟩
    · rintro ⟨f, hf⟩
      refine ⟨⟨f, hf.inj⟩, ?_, hf.indep⟩
      obtain ⟨I,hi⟩ := (raw A).mat.exists_isBase
      change (raw B).mat.IsFlat (Set.range f)
      rw [hf.range_of_base hi]
      exact Matroid.isFlat_closure _
  rw [h]
  exact ⟨fun e => (repSame _).2.trans (e.trans (repSame _).symm.2),
    fun e => (repSame _).symm.2.trans (Raw.Below.trans e (repSame _).2)⟩

theorem rank_cls (A : Object) : data.rank (cls A) = rank A := (repSame (raw A)).1
theorem size_cls (A : Object) : data.size (cls A) = A.n := (repSame (raw A)).size

variable {F : Family} {G H : Set IsoType}

theorem full (hc : IsoClosed F) : cls ⁻¹' (cls '' F) = F := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro A ⟨B,hB,h⟩
  exact hc B hB A ((iso B A).mpr h)

theorem finite (F : Family) : FiniteUpToIso F ↔ (cls '' F).Finite := by
  let fiber (x : IsoType) := {B | x = cls B}
  have he : isoClass = fiber ∘ cls := funext fun A => Set.ext fun B => iso A B
  have hi : Function.Injective fiber := by
    intro x y h
    obtain ⟨A,rfl⟩ := onto y
    exact (show A ∈ fiber x by rw [h]; exact rfl)
  unfold FiniteUpToIso
  rw [he, Set.image_comp]
  exact Set.finite_image_iff hi.injOn

theorem hereditary : Hereditary (cls ⁻¹' G) ↔ data.Closed G := by
  constructor
  · intro h x y hy hxy
    obtain ⟨A,rfl⟩ := onto x
    obtain ⟨B,rfl⟩ := onto y
    exact h.2 B hy A ((flat _ _).mpr hxy)
  · intro h
    constructor
    · intro A hA B he
      change cls B ∈ G
      rwa [← (iso A B).mp he]
    · exact fun B hb A hf => h hb ((flat _ _).mp hf)

theorem sub : cls ⁻¹' H ⊆ cls ⁻¹' G ↔ H ⊆ G :=
  Set.preimage_subset_preimage_iff (by rw [Set.range_eq_univ.mpr onto]; exact Set.subset_univ _)

theorem strict : cls ⁻¹' H ⊂ cls ⁻¹' G ↔ H ⊂ G :=
  and_congr sub (not_congr sub)

theorem minimal : MinimalInfinite (cls ⁻¹' G) ↔ data.Minimal G := by
  have hf (S : Set IsoType) : FiniteUpToIso (cls ⁻¹' S) ↔ S.Finite := by
    rw [finite, Set.image_preimage_eq _ onto]
  constructor
  · rintro ⟨h,hf',hsub⟩
    exact ⟨hereditary.mp h, mt (hf _).mpr hf', fun H hH hc =>
      (hf _).mp (hsub _ (hereditary.mpr hc) (strict.mpr hH))⟩
  · rintro ⟨h,hf',hsub⟩
    refine ⟨hereditary.mpr h, mt (hf _).mp hf', ?_⟩
    intro F hF hs
    have hh := full hF.1
    apply (finite F).mpr
    apply hsub
    · apply strict.mp
      rwa [hh]
    · apply hereditary.mp
      rwa [hh]

theorem growth_eq (F : Family) : growth F = data.growth (cls '' F) := by
  funext k
  apply congrArg (sSup : Set ℕ → ℕ)
  ext n
  constructor
  · rintro ⟨A,ha,hr,rfl⟩
    exact ⟨_,⟨Set.mem_image_of_mem _ ha,(rank_cls A).trans hr⟩,size_cls A⟩
  · rintro ⟨_,⟨⟨A,ha,rfl⟩,hr⟩,rfl⟩
    exact ⟨A,ha,(rank_cls A).symm.trans hr,(size_cls A).symm⟩

theorem rate_eq (F : Family) : rate F = data.rate (cls '' F) := by
  unfold rate FlatData.rate
  rw [growth_eq]

theorem ratio_eq (F : Family) : ratio F = data.ratio (cls '' F) := by
  unfold ratio FlatData.ratio
  rw [growth_eq]

theorem model (A : Object) (s : Shape) (k : ℕ) (p : Finset (Fin k) → Prop)
    (hp : ∀ t, p t ↔ t ∈ shapeWords s k) :
    Model k p A ↔ cls A = data.model s k := by
  have e : p = fun t => t ∈ shapeWords s k := funext fun t => propext (hp t)
  subst p
  change _ ↔ ofRaw (raw A) = ofRaw (Raw.model s k)
  rw [eq_iff, Raw.Same.iff_iso]
  let u := Raw.modelEquiv s k
  constructor
  · rintro ⟨g,hg⟩
    let f := g.trans u.symm
    refine ⟨f, fun I => ?_⟩
    rw [Raw.model_indep_iff, ← Set.image_comp,
      show (Raw.modelEquiv s k) ∘ f = g from funext fun a => u.apply_symm_apply _]
    exact hg I
  · rintro ⟨f,hf⟩
    refine ⟨f.trans u, fun I => ?_⟩
    have hh := hf I
    rw [Raw.model_indep_iff, ← Set.image_comp] at hh
    exact hh

theorem free_eq : free = cls ⁻¹' data.family .free := by
  ext A
  exact exists_congr fun k => (model A .free k _ (by simp [shapeWords])).trans eq_comm

theorem affine_eq : affine = cls ⁻¹' data.family .affine := by
  ext A
  exact exists_congr fun k => (model A .affine k _ (by simp [shapeWords])).trans eq_comm

theorem projective_eq : projective = cls ⁻¹' data.family .projective := by
  ext A
  exact exists_congr fun k => (model A .projective k _ (by simp [shapeWords])).trans eq_comm

theorem classification : Reference015.Classification := by
  intro F h hg
  have hf := full h.1.1
  have hm : data.Minimal (cls '' F) := minimal.mp (by rwa [hf])
  rw [rate_eq] at hg
  rw [free_eq, affine_eq, projective_eq, ← hf]
  rcases IsoType.classification hm hg with h' | h' | h' <;> simp only [h'] <;> tauto

theorem bound_eq (h : MinimalInfinite F) (hne : F ≠ free) :
    1 / 2 ≤ ratio F ∧ (ratio F = 1 / 2 ↔ F = affine) := by
  have hf := full h.1.1
  have hm : data.Minimal (cls '' F) := minimal.mp (by rwa [hf])
  have hnf : cls '' F ≠ data.family .free := by
    intro he
    apply hne
    rw [free_eq, ← he, hf]
  obtain ⟨hb,he⟩ := IsoType.sharp hm hnf
  rw [ratio_eq, affine_eq]
  refine ⟨hb, he.trans ?_⟩
  constructor
  · intro he'
    rw [← he', hf]
  · intro he'
    rw [he', Set.image_preimage_eq _ onto]

theorem lowerBound : Reference015.LowerBound := fun _ h hf => (bound_eq h hf).1

theorem equality : Reference015.Equality := fun _ h hf => (bound_eq h hf).2

theorem attainment : Reference015.Attainment := by
  obtain ⟨hm,hn,hr⟩ := IsoType.attained
  unfold Reference015.Attainment
  rw [affine_eq,free_eq,minimal,ratio_eq,Set.image_preimage_eq _ onto]
  exact ⟨hm,fun h => hn ((Set.preimage_injective.mpr onto) h),hr⟩

theorem corollary : Reference015.Corollary := by
  rintro F hc hu hb hr ⟨m,hm,ha⟩
  have hfull := full hc.1
  have hc' : data.Closed (cls '' F) := hereditary.mp (by rwa [hfull])
  have hu' : data.UnboundedRank (cls '' F) := by
    intro k
    obtain ⟨A,hA,hk⟩ := hu k
    exact ⟨_, Set.mem_image_of_mem _ hA,hk.trans_eq (rank_cls A).symm⟩
  have hb' (k) : BddAbove (data.size '' data.slice (cls '' F) k) := by
    obtain ⟨L,hL⟩ := hb k
    refine ⟨L,?_⟩
    rintro _ ⟨_,⟨⟨A,hA,rfl⟩,hr'⟩,rfl⟩
    rw [size_cls]
    exact hL A hA ((rank_cls A).symm.trans hr')
  have hmiss : data.model .free m ∉ cls '' F := by
    intro hx
    let A := obj (Raw.model .free m)
    have ha' : A ∈ F := hfull ▸ (show A ∈ cls ⁻¹' (cls '' F) from hx)
    apply ha A ha'
    refine ⟨Set.univ, ?_, Raw.free_indep m Set.univ, ?_⟩
    · rw [← A.ground]
      exact A.M.ground_isFlat
    · rw [Set.ncard_univ, Nat.card_fin]
      exact Raw.free_size m
  rw [rate_eq] at hr
  rw [affine_eq,projective_eq,← hfull,sub,sub]
  exact IsoType.binary_subfamily hc' hu' hb' hr hm hmiss

theorem lemmaThree : Reference015.Lemma3 := by
  intro d L hd _
  obtain ⟨ε,he,N,h⟩ := paper_lemma_three d L hd
  refine ⟨ε,he,N,?_⟩
  intro E _ M B hg hb hn r hL hc hu hl
  let := Fintype.ofFinite E
  unfold r at hL hl
  rw [hg, Set.image_univ] at hL hl
  rw [hg,Set.ncard_univ,Nat.card_eq_fintype_card] at hu
  rw [← neg_mul] at hl
  obtain ⟨F,I,hF,hI,hi,hv⟩ := h E M B hg hb
    (fun F I hf hi hd' => hc F hf ⟨I,hi,hd'⟩) hn hL hu hl
  exact ⟨F,hF,⟨I,hI,hi⟩,hv⟩

end
end ProofLab.GeGrowth.Check
