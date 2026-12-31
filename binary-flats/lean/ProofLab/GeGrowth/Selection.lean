import ProofLab.GeGrowth.Label
import ProofLab.GeGrowth.Spectrum
import ProofLab.GeGrowth.Growth
import ProofLab.GeGrowth.Extraction

/-!
# Realizing the support spectrum in a family of finite matroids

The maximum defining `supports` is taken over bases, not over arbitrary
independent sets. When Ramsey selection shrinks a basis, we pass to the
represented closure and transfer the restricted supports across its labelling.
-/

namespace ProofLab.GeGrowth

open Finset
noncomputable section

namespace FlatData

variable {M : Type*} {D : FlatData M}

/-- Concrete finite representatives and their interface with the family.
The map in `restrict` is an embedding onto the actual closure of X.
Binary status is tied to the explicit linear representation predicate. -/
structure Presentation (D : FlatData M) where
  mat (x : M) : Matroid (Fin (D.size x))
  ground (x : M) : (mat x).E = Set.univ
  simple (x : M) : ∀ C : Finset (Fin (D.size x)),
    (mat x).IsCircuit (C : Set _) → 3 ≤ #C
  rank (x : M) (B : Finset (Fin (D.size x))) :
    (mat x).IsBase (B : Set _) → #B = D.rank x
  free (x : M) (X : Finset (Fin (D.size x))) :
    (mat x).Indep (X : Set _) → (mat x).closure (X : Set _) = (X : Set _) →
      D.flat (D.model .free #X) x
  restrict (x : M) (X : Set (Fin (D.size x))) :
    (mat x).Indep X →
    ∃ y, D.flat y x ∧ D.rank y = X.ncard ∧ D.size y = ((mat x).closure X).ncard ∧
      ∃ f : Fin (D.size y) → Fin (D.size x), Function.Injective f ∧
        Set.range f = (mat x).closure X ∧
        (∀ I, (mat y).Indep I ↔ (mat x).Indep (f '' I)) ∧
        ∀ I, f '' (mat y).closure I = (mat x).closure (f '' I)
  binary_iff (x : M) : D.binary x ↔ Binary (mat x)

namespace Presentation

variable (P : Presentation D)

/-- Transfer of a binary representation along a change of the point labels. -/
theorem binary_relabel {E V : Type} [DecidableEq E]
    {N : Matroid E} {N' : Matroid V} (e : V ≃ E)
    (h : ∀ S : Finset V, N'.Indep (S : Set V) ↔ N.Indep (↑(S.image e) : Set E))
    (hb : Binary N) : Binary N' := by
  obtain ⟨col,hcol⟩ := hb
  let g := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.finsetCongr
  refine ⟨fun v => g (col (e v)), fun S => ?_⟩
  let a : ↥S ≃ ↥(S.image e) :=
    e.subtypeEquiv (fun v => by
      simp [mem_image])
  refine ((h S).trans (hcol (S.image e))).trans ?_
  have hc := linearIndependent_equiv (R := ZMod 2) a (f := fun i : ↥(S.image e) => col i.val)
  exact hc.symm.trans (g.toLinearMap.linearIndependent_iff
    (v := fun i : ↥S => col (e i.val)) g.ker).symm

/-- A binary copy of the closure of a tuple gives a binary member of
the family via the chosen actual flat, with no extra existence assumption. -/
theorem binary_copy (x : M) {L d : ℕ} (T : Label L d) (u : Fin d → Fin (D.size x))
    (c : T.Copy (P.mat x) u) (hb : Binary T.N)
    (hinj : Function.Injective u) (hi : (P.mat x).Indep (Set.range u)) :
    ∃ y, D.flat y x ∧ D.rank y = d ∧ D.binary y := by
  obtain ⟨y,hy,hr,_,f,hf,him,hi',_⟩ := P.restrict x _ hi
  have hanchor : c.f '' (T.anchor : Set (Fin T.h)) = Set.range u := by
    rw [Label.anchor, coe_image, coe_univ, Set.image_univ, ← Set.range_comp]
    exact congrArg Set.range (funext c.at_mark)
  have heq : Set.range f = Set.range c.f := by
    rw [him, ← hanchor, c.span _ c.base]
  let e := (Equiv.ofInjective f hf).trans
    ((Set.equivOfEq heq).trans (Equiv.ofInjective c.f c.inj).symm)
  have he : c.f ∘ e = f := by
    funext i
    exact Equiv.apply_ofInjective_symm c.inj
      (Set.equivOfEq heq (Equiv.ofInjective f hf i))
  refine ⟨y,hy,?_,(P.binary_iff y).mpr (binary_relabel e ?_ hb)⟩
  · rw [hr, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro S
    rw [hi', c.indep, coe_image, Set.image_image, ← Function.comp_def, he]

def bases (x : M) : Finset (Finset (Fin (D.size x))) := by
  classical
  exact univ.filter fun B => (P.mat x).IsBase (B : Set _)

theorem mem_bases {x : M} {B : Finset (Fin (D.size x))} :
    B ∈ P.bases x ↔ (P.mat x).IsBase (B : Set _) := by
  classical
  simp [bases]

theorem bases_nonempty (x : M) : (P.bases x).Nonempty := by
  classical
  obtain ⟨B,hB⟩ := (P.mat x).exists_isBase
  exact ⟨B.toFinset,(P.mem_bases).mpr (by rwa [Set.coe_toFinset])⟩

/-- Maximum number of distinct fundamental supports, over all bases of x. -/
def supports (x : M) : ℕ :=
  (P.bases x).sup fun B => #(univ.image (fSupport (P.mat x) B))

theorem supports_le (x : M) : P.supports x ≤ D.size x := by
  refine Finset.sup_le fun B _ => ?_
  exact card_image_le.trans (by simp)

theorem support_count_le (x : M) (B : Finset (Fin (D.size x)))
    (hB : (P.mat x).IsBase (B : Set _)) :
    #(univ.image (fSupport (P.mat x) B)) ≤ P.supports x :=
  le_sup (f := fun A => #(univ.image (fSupport (P.mat x) A))) (P.mem_bases.mpr hB)

/-- The maximum is attained, and we may retain one representative per support. -/
theorem representatives (x : M) :
    ∃ B R : Finset (Fin (D.size x)), (P.mat x).IsBase (B : Set _) ∧
      #R = P.supports x ∧ Set.InjOn (fSupport (P.mat x) B) (R : Set _) := by
  obtain ⟨B,hB,hmax⟩ := exists_mem_eq_sup _ (P.bases_nonempty x)
    (fun A => #(univ.image (fSupport (P.mat x) A)))
  let g := fSupport (P.mat x) B
  obtain ⟨R,hR,hinj⟩ := choose_reps (g := g) (U := univ.image g)
    (fun _ h => by obtain ⟨v,_,hv⟩ := mem_image.mp h; exact ⟨v,hv⟩)
  refine ⟨B, R, P.mem_bases.mp hB, ?_, hinj⟩
  exact (card_image_of_injOn hinj).symm.trans ((congrArg card hR).trans hmax.symm)

/-- Disjoint-support rule under a missing free member. -/
theorem disjoint_union {F : Set M} (hF : D.Closed F)
    {m : ℕ} (hmiss : D.model .free m ∉ F)
    {x : M} (hx : x ∈ F) {B : Finset (Fin (D.size x))}
    (hB : (P.mat x).IsBase (B : Set _)) :
    DisjointSupportUnion B (fun a => ∃ z, fSupport (P.mat x) B z = a) m := by
  apply disjointSupportUnion (P.mat x) (P.ground x) B hB (P.simple x)
  intro X hc hi
  by_contra! h
  have he : (P.mat x).closure (X : Set _) = (X : Set _) :=
    Set.Subset.antisymm h ((P.mat x).subset_closure _ hi.subset_ground)
  apply hmiss
  rw [← hc]
  exact hF hx (P.free x X hi he)

/-- An embedding onto a flat commutes with reading a support. -/
private theorem lift_fSupport {V W : Type} [DecidableEq W]
    {N : Matroid V} {N' : Matroid W} {f : V → W} (hf : Function.Injective f)
    (hcl : ∀ I, f '' N.closure I = N'.closure (f '' I))
    (C : Finset V) (v : V) :
    (fSupport N C v).image f = fSupport N' (C.image f) (f v) := by
  classical
  ext z
  rw [mem_fSupport]
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hic,hn⟩ := mem_fSupport.mp hi
    refine ⟨mem_image_of_mem f hic, ?_⟩
    rw [coe_image, ← Set.image_singleton (f := f), ← Set.image_sdiff hf, ← hcl,
      hf.mem_set_image]
    exact hn
  · rintro ⟨hz,hn⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [coe_image, ← Set.image_singleton (f := f), ← Set.image_sdiff hf, ← hcl,
      hf.mem_set_image] at hn
    exact mem_image.mpr ⟨i,mem_fSupport.mpr ⟨hi,hn⟩,rfl⟩

/-- A basis in the restricted matroid realizes exactly the same supports
as its image inside the original basis. -/
theorem restrict_basis (x : M) {B T : Finset (Fin (D.size x))}
    (hB : (P.mat x).IsBase (B : Set _)) (hT : T ⊆ B) :
    ∃ y, D.flat y x ∧ D.rank y = #T ∧ ∃ C : Finset (Fin (D.size y)),
      (P.mat y).IsBase (C : Set _) ∧ ∃ f : Fin (D.size y) → Fin (D.size x),
      Function.Injective f ∧ C.image f = T ∧
      (∀ v, (fSupport (P.mat y) C v).image f = fSupport (P.mat x) B (f v)) ∧
      ∀ z, fSupport (P.mat x) B z ⊆ T → z ∈ Set.range f := by
  classical
  have hi := hB.indep.subset (coe_subset.mpr hT)
  obtain ⟨y,hy,hr,_,f,hf,him,hi',hcl⟩ := P.restrict x _ hi
  let C := (f ⁻¹' (T : Set _)).toFinset
  have hCT : f '' (C : Set _) = (T : Set _) := by
    simp only [C, Set.coe_toFinset]
    apply Set.image_preimage_eq_of_subset
    rw [him]
    exact (P.mat x).subset_closure _ hi.subset_ground
  have himC : C.image f = T := by
    rw [← coe_inj, coe_image]
    exact hCT
  have hbC : (P.mat y).IsBase (C : Set _) := by
    have hiC : (P.mat y).Indep (C : Set _) := (hi' _).mpr (by rwa [hCT])
    apply hiC.isBase_of_spanning
    rw [Matroid.spanning_iff]
    refine ⟨(Set.image_eq_image hf).mp ?_,hiC.subset_ground⟩
    rw [hcl,hCT,P.ground,Set.image_univ,him]
  refine ⟨y,hy,hr.trans (Set.ncard_coe_finset T),C,hbC,f,hf,himC,?_,?_⟩
  · intro v
    have hv : f v ∈ (P.mat x).closure (T : Set _) := him ▸ Set.mem_range_self v
    rw [lift_fSupport hf hcl, himC, ← fSupport_restrict (P.ground x) hB hT hv]
  · intro z hz
    rw [him]
    exact (fSupport_subset_iff (P.ground x) hB hT).mp hz

/-- Every support lying inside T is still realized on the represented flat,
with the preimage of T as basis. This counts distinct support labels even
if some labels correspond to several points. -/
theorem support_flat (x : M) {B T : Finset (Fin (D.size x))}
    (hB : (P.mat x).IsBase (B : Set _)) (hT : T ⊆ B) :
    ∃ y, D.flat y x ∧ D.rank y = #T ∧
      ∀ W : Finset (Finset (Fin (D.size x))),
        (∀ A ∈ W, A ⊆ T ∧ ∃ z, fSupport (P.mat x) B z = A) → #W ≤ P.supports y := by
  classical
  obtain ⟨y,hy,hr,C,hbC,f,hf,_,hl,hz'⟩ := P.restrict_basis x hB hT
  refine ⟨y,hy,hr,fun W hW => ?_⟩
  let H := univ.image (fSupport (P.mat y) C)
  have sub : W ⊆ H.image (fun A => A.image f) := by
    intro A hA
    obtain ⟨hat,z,hz⟩ := hW A hA
    obtain ⟨v,rfl⟩ := hz' z (by rwa [hz])
    refine mem_image.mpr ⟨fSupport (P.mat y) C v,
      mem_image_of_mem _ (mem_univ v), ?_⟩
    rw [hl, hz]
  exact (card_le_card sub).trans (card_image_le.trans (P.support_count_le y C hbC))

/-- The full support-selection input for the family-level growth argument. -/
theorem supportSpectrum : D.SupportSpectrum P.supports := by
  classical
  refine ⟨P.supports_le, ?_⟩
  intro F hF hun _ m _ hmiss
  have ex (x : F) := P.bases_nonempty x.val
  choose b hb using ex
  have hbase (x : F) := P.mem_bases.mp (hb x)
  let p : ∀ x : F, Finset (Fin (D.size x.val)) → Prop :=
    fun x A => ∃ z, fSupport (P.mat x.val) (b x) z = A
  refine support_spectrum_count (m := m) (ι := ↥F) (α := fun x => Fin (D.size x.val))
    b p ?_ ?_ ?_ D.rank F P.supports ?_
  · intro n
    obtain ⟨x,hx,hn⟩ := hun n
    exact ⟨⟨x,hx⟩, (P.rank x _ (hbase ⟨x,hx⟩)).symm ▸ hn⟩
  · exact fun x i hi => ⟨i,fSupport_basis (hbase x) hi⟩
  · exact fun x => P.disjoint_union hF hmiss x.property (hbase x)
  · intro x T hT
    obtain ⟨y,hy,hr,hcard⟩ := P.support_flat x.val (hbase x) hT
    exact ⟨y,hF x.property hy,hr,hcard⟩

end Presentation
end FlatData
end
end ProofLab.GeGrowth
