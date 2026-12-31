import ProofLab.GeGrowth.Paper
import ProofLab.GeGrowth.Combine
import ProofLab.GeGrowth.Quotient
import ProofLab.GeGrowth.FreeInto
import ProofLab.GeGrowth.Geometry
import ProofLab.GeGrowth.RawModel

/-! # Binary flats at the critical growth rate

The statements in this file specialize the entire argument to the quotient
of actual finite simple matroids by independent-set preserving bijections.
There is no hypothesis about representability, extraction or classification.
-/

namespace ProofLab.GeGrowth.IsoType
open Filter
noncomputable section

private theorem eq_model {x : IsoType} {i : Shape}
    (h : x.rep.Below (Raw.model i x.rep.rank)) :
    x = ofRaw (Raw.model i x.rep.rank) :=
  (ofRaw_rep x).symm.trans ((eq_iff _ _).mpr ⟨(Raw.model_rank _ _).symm,h⟩)

def data : FlatData IsoType where
  rank x := x.rep.rank
  size x := x.rep.size
  flat x y := x.rep.Below y.rep
  binary x := Binary x.rep.mat
  model i n := ofRaw (Raw.model i n)
  refl x := Raw.Below.refl x.rep
  trans := Raw.Below.trans
  same_rank := same_rank
  lower := lower
  model_rank i n := (repSame _).1.trans (Raw.model_rank i n)
  model_flat := by
    intro x i n h
    obtain ⟨_,hf⟩ := h.trans (repSame _).2
    exact eq_model (Raw.model_flat hf)
  small := fun {x} h => eq_model (Raw.small x.rep h)
  affine_size n := (repSame _).size.trans (Raw.affine_size n)
  projective_size n := (repSame _).size.trans (Raw.projective_size n)

def presentation : data.Presentation where
  mat x := x.rep.mat
  ground x := x.rep.ground
  simple x := x.rep.simple
  rank x B h := by
    change B.card = x.rep.rank
    exact (Set.ncard_coe_finset B).symm.trans (x.rep.rank_eq h).symm
  free x X hi hc := (repSame _).2.trans (x.rep.free_into X hi hc)
  restrict := by
    intro x X hi
    obtain ⟨w,hr,hs,f,hf,hX⟩ := x.rep.restrict X hi
    obtain ⟨he,g,hg⟩ := repSame w
    have h := hg.trans hf
    refine ⟨ofRaw w, ⟨_,h⟩, he.trans hr, (repSame w).size.trans hs,
      f ∘ g, h.inj, ?_, h.indep, h.cl⟩
    change Set.range (f ∘ g) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr (hg.bijective he).surjective, Set.image_univ]
    exact hX
  binary_iff _ := Iff.rfl

theorem recognizes : presentation.RecognizesGeometry := by
  intro x k pg h
  exact (repSame _).2.trans (x.rep.geometry_into k pg h)

theorem finite_iff_size_bounded (F : Set IsoType) :
    F.Finite ↔ BddAbove ((fun x => x.rep.size) '' F) := by
  refine ⟨fun h => (h.image _).bddAbove, ?_⟩
  rintro ⟨N,hN⟩
  have fin (n : ℕ) : {x : Raw | x.size = n}.Finite := by
    let f : Raw → Set (Fin n) → Prop := fun x I =>
      ∃ h : n = x.size, x.mat.Indep (finCongr h '' I)
    apply Set.Finite.of_finite_image (f := f) (Set.toFinite _)
    rintro ⟨k,M,hM,hM'⟩ (h : k = n) ⟨l,L,hL,hL'⟩ (g : l = n) he
    subst k l
    have heq : M = L := by
      apply Matroid.ext_indep (hM.trans hL.symm)
      intro I _
      simpa [f] using Iff.of_eq (congrFun he I)
    subst L
    rfl
  apply (((Set.finite_Iic N).biUnion (t := fun n => {x : Raw | x.size = n})
        (fun n _ => fin n)).image ofRaw).subset
  intro x hx
  refine ⟨x.rep, Set.mem_iUnion₂.mpr ⟨x.rep.size, ?_, rfl⟩, ofRaw_rep _⟩
  exact hN (Set.mem_image_of_mem _ hx)

variable {F : Set IsoType}

/-- Corollary 4, including nonminimal families. -/
theorem binary_subfamily (hc : data.Closed F) (hu : data.UnboundedRank F)
    (hf : ∀ n, BddAbove (data.size '' data.slice F n)) (hr : data.rate F ≤ 2)
    {m : ℕ} (hm : 2 ≤ m) (hmiss : data.model .free m ∉ F) :
    data.family .affine ⊆ F ∨ data.family .projective ⊆ F :=
  FlatData.binary_subfamily presentation.extraction
    (presentation.primeTwoFlats recognizes) hc hu (fun n =>
      (finite_iff_size_bounded _).mpr (hf n)) hr hm hmiss

/-- Theorem 1. -/
theorem classification (h : data.Minimal F) (hg : data.rate F ≤ 2) :
    F = data.family .free ∨ F = data.family .affine ∨ F = data.family .projective :=
  presentation.classified recognizes h hg

theorem growth_gap (h : data.Minimal F) (hf : F ≠ data.family .free)
    (ha : F ≠ data.family .affine) (hp : F ≠ data.family .projective) :
    ∃ b : ℝ, 2 < b ∧ ∀ᶠ n : ℕ in atTop, b ^ n ≤ (data.growth F n : ℝ) := by
  apply FlatData.eventual_growth_gap
  exact lt_of_not_ge fun hg => hp (((classification h hg).resolve_left hf).resolve_left ha)

/-- The universal lower bound and its complete equality case. -/
theorem sharp (h : data.Minimal F) (hf : F ≠ data.family .free) :
    1 / 2 ≤ data.ratio F ∧ (data.ratio F = 1 / 2 ↔ F = data.family .affine) :=
  presentation.optimal recognizes h hf

theorem minimal_model (i : Shape) : data.Minimal (data.family i) := by
  refine ⟨?_, Set.infinite_range_of_injective
    (Function.LeftInverse.injective (g := data.rank) (data.model_rank i)), ?_⟩
  · rintro x y ⟨n, rfl⟩ h
    exact ⟨_, (data.model_flat h).symm⟩
  intro H hsub hc
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := Set.exists_of_ssubset hsub
  apply ((Set.finite_Iio n).image (data.model i)).subset
  intro x hx
  obtain ⟨k,rfl⟩ := hsub.1 hx
  exact ⟨k, lt_of_not_ge (fun h => hn (hc hx (data.model_lower i h))), rfl⟩

/-- The sharp value is attained in the stated class. -/
theorem attained : data.Minimal (data.family .affine) ∧
    data.family .affine ≠ data.family .free ∧ data.ratio (data.family .affine) = 1 / 2 := by
  refine ⟨minimal_model _, ?_, data.ratio_affine⟩
  intro he
  have h := congrArg (fun G => data.growth G 3) he
  have hf : data.size (data.model .free 3) = 3 :=
    (repSame _).size.trans (Raw.free_size 3)
  change data.growth (data.family .affine) 3 = data.growth (data.family .free) 3 at h
  rw [data.growth_family, data.growth_family, hf, data.affine_size 2] at h
  norm_num at h

/-- Lemma 2. The same unbounded set of support sizes works across ranks.
In particular all subsets in a layer within K of half the rank occur. -/
theorem support_selection {F : Set IsoType} (hc : data.Closed F)
    (hu : data.UnboundedRank F) {m : ℕ} (hmiss : data.model .free m ∉ F) :
    ∃ S : Set ℕ, (∀ t : ℕ, ∃ u ∈ S, t < u) ∧
      ∃ K : ℕ, ∀ n ≥ 2 * (K + 1), ∃ x ∈ F, data.rank x = n ∧
        ∃ B : Finset (Fin (data.size x)), (presentation.mat x).IsBase (B : Set _) ∧
        (∀ A ⊆ B, A.Nonempty →
          ((∃ z, fSupport (presentation.mat x) B z = A) ↔ A.card ∈ S)) ∧
        ∃ s ∈ S, n / 2 ≤ s ∧ s ≤ n / 2 + K ∧ s ≤ n := by
  classical
  have ex (x : F) := presentation.bases_nonempty x.val
  choose b hb using ex
  have base (x : F) := presentation.mem_bases.mp (hb x)
  let p : ∀ x : F, Finset (Fin (data.size x.val)) → Prop :=
    fun x A => ∃ z, fSupport (presentation.mat x.val) (b x) z = A
  have hun (n : ℕ) : ∃ x : F, n ≤ (b x).card := by
    obtain ⟨x,hx,hn⟩ := hu n
    exact ⟨⟨x,hx⟩,(presentation.rank x _ (base ⟨x,hx⟩)).symm ▸ hn⟩
  obtain ⟨S,h1,hpos,realizes⟩ := support_spectrum (α := fun x : F => Fin (data.size x.val))
    b p hun (fun x i hi => ⟨i,fSupport_basis (base x) hi⟩)
  have sums := spectrum_finiteSums (α := fun x : F => Fin (data.size x.val))
    (m := m) b p hpos realizes (fun x => presentation.disjoint_union hc hmiss x.property (base x))
  obtain ⟨K,hK⟩ := finiteSums_central h1 hpos sums
  refine ⟨S, ?_, K, ?_⟩
  · intro t
    obtain ⟨u,hu',hl,_⟩ := hK (2*(t+K+1)) (by omega)
    exact ⟨u,hu',by omega⟩
  intro n hn
  obtain ⟨x,T,hT,ht,hl⟩ := realizes n
  obtain ⟨y,hy,hr,C,hC,f,hf,hfc,hs,hz⟩ := presentation.restrict_basis x.val (base x) hT
  refine ⟨y,hc x.property hy,hr.trans ht,C,hC,?_,hK n hn⟩
  intro A hA ha
  have ht' : A.image f ⊆ T := hfc ▸ Finset.image_subset_image hA
  have iff' := hl _ ht' (ha.image f)
  rw [Finset.card_image_of_injective _ hf] at iff'
  refine Iff.trans ?_ iff'
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨f z,(hs z).symm⟩
  · rintro ⟨z,h⟩
    obtain ⟨v,rfl⟩ := hz z (by rwa [h])
    exact ⟨v, Finset.image_injective hf ((hs v).trans h)⟩

theorem model_low_rate (i : Shape) :
    data.Minimal (data.family i) ∧ data.rate (data.family i) ≤ 2 := by
  refine ⟨minimal_model i, (data.rate_le_two_iff _).mpr ?_⟩
  intro b hb N
  refine ⟨N+1, by omega, ?_⟩
  have h : data.size (data.model i (N+1)) ≤ 2^(N+1) := by
    cases i with
    | affine => rw [data.affine_size,pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide)
    | projective => rw [data.projective_size]; exact Nat.sub_le _ _
    | free =>
      have hf : data.size (data.model .free (N+1)) = N+1 :=
        (repSame _).size.trans (Raw.free_size _)
      rw [hf]
      exact (Nat.lt_two_pow_self).le
  rw [data.growth_family]
  have h' : (data.size (data.model i (N+1)) : ℝ) ≤ 2^(N+1) := by exact_mod_cast h
  exact h'.trans_lt (pow_lt_pow_left₀ hb (by norm_num) (by omega))

theorem affine_example : ∃ F, data.Closed F ∧ data.UnboundedRank F ∧
    (∀ n, BddAbove (data.size '' data.slice F n)) ∧ data.rate F ≤ 2 ∧
    data.model .free 3 ∉ F := by
  obtain ⟨hm,hr⟩ := model_low_rate .affine
  refine ⟨_,hm.1,hm.unbounded,fun n => ((hm.finite_slice n).image _).bddAbove,hr,?_⟩
  rintro ⟨n,hn⟩
  have h := congrArg data.rank hn
  rw [data.model_rank,data.model_rank] at h
  subst n
  have he := congrArg data.size hn
  have hf : data.size (data.model .free 3) = 3 :=
    (repSame _).size.trans (Raw.free_size 3)
  rw [data.affine_size 2,hf] at he
  norm_num at he

end
end ProofLab.GeGrowth.IsoType
