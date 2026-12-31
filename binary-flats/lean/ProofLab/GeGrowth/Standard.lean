import ProofLab.GeGrowth.BinaryGeometry
import ProofLab.GeGrowth.Family
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-! # Concrete free, binary affine and binary projective matroids

Columns are the characteristic functions of singletons, odd subsets or
nonempty subsets of a finite coordinate set. The constructions also give
the empty matroid at rank zero.
-/

namespace ProofLab.GeGrowth
open Finset
variable {E : Type} {k : ℕ} {s : Shape} {M : Matroid E}

/-- Finite vector matroid over the binary field. -/
noncomputable def vectorMatroid [Finite E] (v : E → Fin k → ZMod 2) : Matroid E := by
  refine (IndepMatroid.ofFinitary Set.univ (LinearIndepOn (ZMod 2) v)
    (linearIndepOn_empty _ _) (fun _ _ h hs => h.mono hs)
    ?_ (fun I h => h I Set.Subset.rfl (Set.toFinite _)) (fun _ _ => Set.subset_univ _)).matroid
  intro I B hi himax hb
  by_contra! h
  have hle : Submodule.span (ZMod 2) (v '' B) ≤ Submodule.span (ZMod 2) (v '' I) := by
    rw [Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    by_contra hx'
    exact h x ⟨hx, fun hxI => hx' (Submodule.subset_span (Set.mem_image_of_mem _ hxI))⟩
      (hi.insert hx')
  apply himax
  refine ⟨hi, ?_⟩
  intro J hj hij x hx
  by_contra hxi
  apply hj.notMem_span hx
  have hsub : I ⊆ J \ {x} := Set.subset_sdiff_singleton hij hxi
  apply Submodule.span_mono (Set.image_mono hsub)
  apply hle
  by_contra hx'
  have hxb : x ∉ B := fun hmem => hx' (Submodule.subset_span (Set.mem_image_of_mem _ hmem))
  exact hb.not_prop_of_ssuperset (Set.ssubset_insert hxb) (hb.1.insert hx')

theorem vectorMatroid_indep_iff [Finite E] {v : E → Fin k → ZMod 2} {I : Set E} :
    (vectorMatroid v).Indep I ↔ LinearIndependent (ZMod 2) (fun i : ↥I => v i.val) := Iff.rfl

theorem vectorMatroid_ground [Finite E] (v : E → Fin k → ZMod 2) :
    (vectorMatroid v).E = Set.univ := rfl

def shapeWords (s : Shape) (k : ℕ) : Finset (Finset (Fin k)) :=
  match s with
    | .free => univ.filter (fun t => t.card = 1)
    | .projective => univ.filter (fun t => t.Nonempty)
    | .affine => univ.filter (fun t => Odd t.card)

def stdCol (s : Shape) (k : ℕ) (t : ↥(shapeWords s k)) (i : Fin k) : ZMod 2 :=
  if i ∈ t.val then 1 else 0

noncomputable def standard (s : Shape) (k : ℕ) : Matroid ↥(shapeWords s k) :=
  vectorMatroid (stdCol s k)

theorem standard_ground (s : Shape) (k : ℕ) : (standard s k).E = Set.univ := rfl

theorem standard_indep_iff {I : Set ↥(shapeWords s k)} :
    (standard s k).Indep I ↔ LinearIndependent (ZMod 2) (fun t : ↥I => stdCol s k t.val) :=
  Iff.rfl


theorem shapeWord_nonempty (w : ↥(shapeWords s k)) : w.val.Nonempty := by
  have h := w.property
  rw [← Finset.card_pos]
  cases s <;> simp only [shapeWords, mem_filter, mem_univ, true_and, ← Finset.card_pos,
    Nat.odd_iff] at h <;> omega

private theorem stdCol_inj : Function.Injective (stdCol s k) := by
  intro x y h
  apply Subtype.ext
  ext i
  have hi := congrFun h i
  by_cases hx : i ∈ x.val <;> by_cases hy : i ∈ y.val <;>
    simp [stdCol,hx,hy] at hi ⊢

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

private theorem iso_standard (v : E → W) (w : Fin k → W)
    (hv : Function.Injective v) (hw : LinearIndependent (ZMod 2) w)
    (hcov : ∀ y, ∃ t : ↥(shapeWords s k), v y = ∑ i ∈ t.val, w i)
    (hex : ∀ t : ↥(shapeWords s k), ∃ y, v y = ∑ i ∈ t.val, w i) :
    ∃ e : E ≃ ↥(shapeWords s k), ∀ I : Set E,
      LinearIndependent (ZMod 2) (fun i : ↥I => v i.val) ↔ (standard s k).Indep (e '' I) := by
  let F := Fintype.linearCombination (ZMod 2) w
  have hF : Function.Injective F := hw.fintypeLinearCombination_injective
  let g := F ∘ stdCol s k
  have hg : Function.Injective g := hF.comp stdCol_inj
  have eval (t : ↥(shapeWords s k)) : g t = ∑ i ∈ t.val, w i := by
    simp [g, F, stdCol, Fintype.linearCombination_apply, ite_smul, sum_ite_mem]
  choose f hf using hcov
  have he (y : E) : g (f y) = v y := (eval _).trans (hf y).symm
  have hinj : Function.Injective f := fun x y heq => hv
    ((he x).symm.trans ((congrArg g heq).trans (he y)))
  have hsur : Function.Surjective f := by
    intro t
    obtain ⟨y,hy⟩ := hex t
    exact ⟨y,hg ((he y).trans (hy.trans (eval t).symm))⟩
  let e := Equiv.ofBijective f ⟨hinj,hsur⟩
  refine ⟨e,fun I => ?_⟩
  let u := Equiv.Set.image e I e.injective
  rw [standard_indep_iff, ← linearIndependent_equiv u,
       ← F.linearIndependent_iff (LinearMap.ker_eq_bot.mpr hF)]
  have heq : (fun i : ↥I => v i.val) = F ∘
      ((fun t : ↥(e '' I) => stdCol s k t.val) ∘ u) := funext fun i => (he _).symm
  rw [heq]

private theorem binary_subset_sum (v : Fin k → W) {w : W}
    (hw : w ∈ Submodule.span (ZMod 2) (Set.range v)) :
    ∃ t : Finset (Fin k), w = ∑ i ∈ t, v i := by
  rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hw
  obtain ⟨c,rfl⟩ := hw
  refine ⟨univ.filter (fun i => c i = 1), ?_⟩
  rw [Fintype.linearCombination_apply, Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have hc : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hc (c i) with h|h <;> simp [h]

theorem standard_full_copy {l : ℕ} (_hE : M.E = Set.univ)
    (v : E → Fin l → ZMod 2)
    (hv : ∀ I : Set E, M.Indep I ↔ LinearIndependent (ZMod 2) (fun i : ↥I => v i.val))
    (a : Fin k → E) (hinj : Function.Injective a) (ha : M.IsBase (Set.range a))
    (hpat : ∀ t : Finset (Fin k), t.Nonempty →
      ((∃ y, v y = ∑ i ∈ t, v (a i)) ↔ t ∈ shapeWords s k))
    (hnz : ∀ y, v y ≠ 0) (hv_inj : Function.Injective v) :
    ∃ e : E ≃ ↥(shapeWords s k), ∀ I : Set E, M.Indep I ↔ (standard s k).Indep (e '' I) := by
  have hi := (hv _).mp ha.indep
  have hli : LinearIndependent (ZMod 2) (fun i => v (a i)) :=
    hi.comp _ (Equiv.ofInjective a hinj).injective
  have hcov (y : E) : ∃ t : ↥(shapeWords s k), v y = ∑ i ∈ t.val, v (a i) := by
    have hmem : v y ∈ Submodule.span (ZMod 2) (Set.range (fun i => v (a i))) := by
      rw [Set.range_comp']
      by_contra h
      have h' : LinearIndepOn (ZMod 2) v (Set.range a) := hi
      have hy := ha.mem_of_insert_indep ((hv _).mpr (h'.insert h))
      exact h (Submodule.subset_span (Set.mem_image_of_mem _ hy))
    obtain ⟨t, ht⟩ := binary_subset_sum _ hmem
    have hn : t.Nonempty := by
      by_contra! he
      exact hnz y (by simpa [he] using ht)
    exact ⟨⟨t,(hpat t hn).mp ⟨y,ht⟩⟩,ht⟩
  obtain ⟨e,he⟩ := iso_standard v _ hv_inj hli hcov
    (fun t => (hpat t.val (shapeWord_nonempty t)).mpr t.property)
  exact ⟨e,fun I => (hv I).trans (he I)⟩


theorem Represents.set_iff [Finite E] {v : E → Finset E → ZMod 2}
    (hv : Represents M v) (S : Set E) :
    M.Indep S ↔ LinearIndependent (ZMod 2) (fun i : ↥S => v i.val) := by
  classical
  let := Fintype.ofFinite E
  have h : ∀ T : Finset E, M.Indep (T : Set E) ↔
      LinearIndependent (ZMod 2) (fun i : ↥(T : Set E) => v i.val) := hv
  let P := fun T : Set E => M.Indep T ↔ LinearIndependent (ZMod 2) (fun i : ↥T => v i.val)
  exact Eq.mp (congrArg P (Set.coe_toFinset S)) (h S.toFinset)

/-- The extracted ambient flat is isomorphic, on every subset, to the
concrete vector matroid on nonempty or odd characteristic functions. -/
theorem GeometryFlat.standard_copy [Finite E] {pg : Bool} (hg : GeometryFlat M k pg) :
    ∃ X : Set E, M.closure X = X ∧
      ∃ e : ↥X ≃ ↥(shapeWords (if pg then .projective else .affine) k),
       ∀ S : Set ↥X, M.Indep (Subtype.val '' S) ↔
         (standard (if pg then .projective else .affine) k).Indep (e '' S) := by
  obtain ⟨X,v,x,hv,hx,hi,hcl,_,hinj,hcov,hex⟩ := hg
  let sh := if pg then Shape.projective else .affine
  have hmem (t : Finset (Fin k)) (ht : t.Nonempty) :
      t ∈ shapeWords sh k ↔ pg = true ∨ Odd t.card := by
    cases pg <;> simp [sh,shapeWords,ht]
  let v' : ↥X → Finset E → ZMod 2 := fun z => v z.val
  have hv' : Function.Injective v' :=
    fun a b h => Subtype.ext (hinj a.property b.property h)
  have hx' : LinearIndependent (ZMod 2) (fun i => v (x i)) :=
    ((hv.set_iff _).mp hi).comp _ (Equiv.ofInjective x hx).injective
  have hcov' (y : ↥X) :
      ∃ t : ↥(shapeWords sh k), v' y = ∑ i ∈ t.val, v (x i) := by
    obtain ⟨t, ht, he⟩ := hcov y y.property
    exact ⟨⟨t, (hmem _ ht).mpr ((hex _ ht).mp ⟨y,y.property,he⟩)⟩,he⟩
  have hex' (t : ↥(shapeWords sh k)) :
      ∃ y : ↥X, v' y = ∑ i ∈ t.val, v (x i) := by
    have ht := shapeWord_nonempty t
    obtain ⟨y,hy,he⟩ := (hex _ ht).mpr ((hmem _ ht).mp t.property)
    exact ⟨⟨y,hy⟩,he⟩
  obtain ⟨e, he⟩ := iso_standard _ _ hv' hx' hcov' hex'
  refine ⟨X,by rw [hcl, M.closure_closure],e,fun S => ?_⟩
  rw [hv.set_iff, ← linearIndependent_equiv
    (Equiv.Set.image (Subtype.val : ↥X → E) S Subtype.val_injective)]
  exact he S

def singleLabel (k : ℕ) (i : Fin k) : ↥(shapeWords .free k) :=
  ⟨{i},by simp [shapeWords]⟩

noncomputable def freeEquiv (k : ℕ) : Fin k ≃ ↥(shapeWords .free k) := by
  apply Equiv.ofBijective (singleLabel k)
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    simpa [singleLabel] using he
  · intro x
    have h := x.property
    simp only [shapeWords, mem_filter, mem_univ, true_and, card_eq_one] at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Subtype.ext hi.symm⟩

theorem free_standard_indep (S : Set ↥(shapeWords .free k)) :
    (standard .free k).Indep S := by
  have hi : LinearIndependent (ZMod 2) (stdCol .free k) := by
    rw [← linearIndependent_equiv (freeEquiv k), Fintype.linearIndependent_iff]
    intro f hf i
    have he := congrFun hf i
    rw [Finset.sum_apply] at he
    change ∑ j, (f j • stdCol .free k (singleLabel k j)) i = (0 : ZMod 2) at he
    simpa [stdCol, singleLabel] using he
  rw [standard_indep_iff]
  exact hi.comp _ Subtype.val_injective

theorem free_standard_copy [Finite E] {X : Set E} (hi : M.Indep X) :
    ∃ e : ↥X ≃ ↥(shapeWords .free X.ncard), ∀ S : Set ↥X,
      M.Indep (Subtype.val '' S) ↔ (standard .free X.ncard).Indep (e '' S) := by
  let := Fintype.ofFinite ↥X
  have hc : Fintype.card ↥X = X.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  refine ⟨(Fintype.equivFinOfCardEq hc).trans (freeEquiv _), fun S => iff_of_true
      (hi.subset ?_) (free_standard_indep _)⟩
  rintro _ ⟨a,_,rfl⟩
  exact a.property


end ProofLab.GeGrowth
