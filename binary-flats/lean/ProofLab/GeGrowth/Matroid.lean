import Mathlib.Combinatorics.Matroid.Circuit
import ProofLab.GeGrowth.Parity

/-! # Binary pattern laws on a finite mathlib matroid

The ambient labels are precisely the ground set of the small flat.
Only the single-coordinate swaps from the marked basis are needed.
-/

namespace ProofLab.GeGrowth

open Finset

variable {E : Type} [DecidableEq E] [Fintype E]
variable {M : Matroid E} {A B C D : Finset E} {p : Finset E → ℝ}

omit [Fintype E] in
theorem basis_exchange (hE : M.E = Set.univ) (hA : M.IsBase (A : Set E))
    {y i : E} (hy : y ∉ A) (hD : M.IsCircuit (D : Set E)) (hs : D ⊆ insert y A)
    (hi : i ∈ D) (hne : i ≠ y) : M.IsBase (↑(insert y (A.erase i)) : Set E) := by
  have hys : y ∉ (A : Set E) := hy
  have hcl : y ∈ M.closure (A : Set E) := by rw [hA.closure_eq, hE]; trivial
  have hsub : (D : Set E) ⊆ insert y (A : Set E) := by
    rwa [← Finset.coe_insert, Finset.coe_subset]
  have heq := hD.eq_fundCircuit_of_subset hA.indep hsub
  have hmem : i ∈ M.fundCircuit y A := heq ▸ (show i ∈ (D : Set E) from hi)
  rw [Finset.coe_insert, Finset.coe_erase]
  apply hA.exchange_isBase_of_indep hys
  rw [Set.insert_sdiff_singleton_comm hne.symm]
  exact (hA.indep.mem_fundCircuit_iff hcl hys).mp hmem

theorem basis_spans_by (hE : M.E = Set.univ) (hA : M.IsBase (A : Set E)) :
    SpansBy (fun S : Finset E => M.IsCircuit (S : Set E)) A := by
  classical
  intro y hy
  refine ⟨(M.fundCircuit y A).toFinset, ?_, ?_, ?_⟩
  · simp only [Set.coe_toFinset]
    exact hA.fundCircuit_isCircuit (by rw [hE]; trivial) hy
  · simpa using M.mem_fundCircuit y A
  · rw [Set.toFinset_subset, Finset.coe_insert]
    exact M.fundCircuit_subset_insert _ _

/-- All incidence and exchange hypotheses are supplied by mathlib. -/
theorem matroid_binary_of_anchor (hE : M.E = Set.univ)
    (hA : M.IsBase (A : Set E)) (hp : ∀ x, 0 ≤ p x)
    (hn : ∀ D : Finset E, M.IsCircuit (D : Set E) → NoSingle p D)
    (ha : Uniform p A)
    (hc : ∀ y ∉ A, ∀ i ∈ A, M.IsBase (↑(insert y (A.erase i)) : Set E) →
      ConditionalBits p (A.erase i) y) :
    HasBinaryColumns (fun S : Finset E => M.Indep (S : Set E)) := by
  classical
  refine binary_of_anchor (Base := fun S : Finset E => M.IsBase (S : Set E))
    hp ?_ ?_ ?_ hn hA ha ?_ (fun _ h => basis_spans_by hE h) ?_
  · intro S hs
    obtain ⟨B, hB, hsub⟩ := hs.exists_isBase_superset
    exact ⟨B.toFinset, by simpa, Finset.coe_subset.mp (by simpa)⟩
  · intro S hs
    obtain ⟨D, hsub, hD⟩ := ((Matroid.not_indep_iff
      (show (S : Set E) ⊆ M.E by rw [hE]; exact Set.subset_univ _)).mp hs).exists_isCircuit_subset
    exact ⟨D.toFinset, by simpa, Set.toFinset_nonempty.mpr hD.nonempty,
      Set.toFinset_subset.mpr hsub⟩
  · intro D hD i hi
    rw [Finset.coe_erase]
    exact hD.sdiff_singleton_indep hi
  · intro B hB
    simpa only [Set.ncard_coe_finset] using hB.ncard_eq_ncard_of_isBase hA
  · exact fundamental_uniform (Base := fun B : Finset E => M.IsBase (B : Set E)) hn ha
      (fun _ hy _ hD _ hs _ hi hne => basis_exchange hE hA hy hD hs hi hne) hc


/-- The ambient support of x on U. This definition works for a partial
independent set as well, when considering the flat spanned by U. -/
noncomputable def fSupport (M : Matroid E) (U : Finset E) (x : E) : Finset E := by
  classical
  exact U.filter (fun i => x ∉ M.closure ((U : Set E) \ {i}))

omit [Fintype E] [DecidableEq E] in
theorem mem_fSupport {U : Finset E} {x i : E} :
    i ∈ fSupport M U x ↔ i ∈ U ∧ x ∉ M.closure ((U : Set E) \ {i}) := by
  classical
  simp only [fSupport, Finset.mem_filter]

omit [Fintype E] in
theorem fSupport_basis (hU : M.IsBase (A : Set E)) {x} (hx : x ∈ A) :
    fSupport M A x = {x} := by
  ext i
  rw [mem_fSupport, mem_singleton]
  refine ⟨fun ⟨hi,h⟩ => ?_, ?_⟩
  · by_contra hne
    exact h (M.subset_closure _ (Set.sdiff_subset.trans hU.subset_ground) ⟨hx, Ne.symm hne⟩)
  · rintro rfl
    exact ⟨hx, hU.indep.notMem_closure_sdiff_of_mem hx⟩

variable {V : Type} {N : Matroid V}

omit [Fintype E] in
/-- Any coordinate read on the image of a labelled circuit avoids
singletons. The independent ambient basis is only used through its
coordinate hyperplanes, so this statement allows arbitrary U. -/
theorem fSupport_no_singleton {f : E → V} {U : Finset V} {i : V} {r : Finset E}
    (hD : N.IsCircuit (f '' (D : Set E)))
    (hr : ∀ e, e ∈ r ↔ i ∈ fSupport N U (f e)) (e : E) : r ∩ D ≠ {e} := by
  intro heq
  obtain ⟨hr',he⟩ := mem_inter.mp (show e ∈ r ∩ D by rw [heq]; exact mem_singleton_self e)
  obtain ⟨hi,hout⟩ := mem_fSupport.mp ((hr e).mp hr')
  apply hout
  have hsub : (f '' (D : Set E)) \ {f e} ⊆ N.closure ((U : Set V) \ {i}) := by
    rintro _ ⟨⟨x,hx,rfl⟩,hne⟩
    by_contra h
    have he' : x ∈ r ∩ D := mem_inter.mpr ⟨(hr x).mpr (mem_fSupport.mpr ⟨hi,h⟩),hx⟩
    rw [heq, mem_singleton] at he'
    exact hne (congrArg f he')
  exact Matroid.closure_subset_closure_of_subset_closure hsub
    (hD.subset_closure_sdiff_singleton (f e) (Set.mem_image_of_mem f he))


omit [DecidableEq E] [Fintype E] in
/-- A coordinate used by a spanned point occurs somewhere in the spanning set. -/
theorem fSupport_mem_of_closure {x i : E} {X : Set E} (hx : x ∈ M.closure X)
    (hi : i ∈ fSupport M A x) : ∃ y ∈ X, i ∈ fSupport M A y := by
  obtain ⟨hia,hout⟩ := mem_fSupport.mp hi
  by_contra! h
  apply hout
  refine Matroid.closure_subset_closure_of_subset_closure ?_ hx
  intro z hz
  by_contra hnot
  exact h z hz (mem_fSupport.mpr ⟨hia,hnot⟩)

omit [DecidableEq E] [Fintype E] in
theorem fSupport_mem_of_circuit {x i : E} {X : Set E}
    (hX : M.IsCircuit X) (hx : x ∈ X) (hi : i ∈ fSupport M A x) :
    ∃ y ∈ X, y ≠ x ∧ i ∈ fSupport M A y := by
  obtain ⟨y,⟨hy,hyx⟩,hiy⟩ :=
    fSupport_mem_of_closure (hX.subset_closure_sdiff_singleton x hx) hi
  exact ⟨y,hy,hyx,hiy⟩

omit [Fintype E] in
theorem choose_reps {g : E → Finset E} {U : Finset (Finset E)}
    (hs : ∀ s ∈ U, ∃ x, g x = s) :
    ∃ X : Finset E, X.image g = U ∧ Set.InjOn g (X : Set E) := by
  let pick : ↥U → E := fun s => Classical.choose (hs _ s.property)
  have right (s : ↥U) : g (pick s) = s.val := Classical.choose_spec (hs _ s.property)
  refine ⟨U.attach.image pick, ?_, ?_⟩
  · ext s
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      rw [right]
      exact t.property
    · intro h
      exact ⟨pick ⟨s,h⟩, mem_image_of_mem _ (mem_attach _ _), right ⟨s,h⟩⟩
  · intro x hx y hy he
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    rw [right,right] at he
    exact congrArg pick (Subtype.ext he)

omit [Fintype E] in
/-- Disjoint nonempty supports force independence. -/
theorem indep_of_supports (hE : M.E = Set.univ)
    (hn : ∀ x ∈ C, (fSupport M A x).Nonempty)
    (hd : (C : Set E).PairwiseDisjoint (fSupport M A)) : M.Indep (C : Set E) := by
  rw [Matroid.indep_iff_forall_notMem_closure_sdiff (by rw [hE]; exact Set.subset_univ _)]
  intro x hx hcl
  obtain ⟨i,hi⟩ := hn x hx
  obtain ⟨y,⟨hy,hne⟩,hiy⟩ := fSupport_mem_of_closure hcl hi
  exact hne (Finset.pairwiseDisjoint_iff.mp hd hy hx ⟨i,mem_inter.mpr ⟨hiy,hi⟩⟩)

omit [Fintype E] in
/-- The support of the extra point is exactly the union of supports
of the remaining points of its circuit. -/
theorem support_union_of_circuit {y : E} (hD : M.IsCircuit (D : Set E)) (hy : y ∈ D)
    (hd : (↑(D.erase y) : Set E).PairwiseDisjoint (fSupport M A)) :
    fSupport M A y = ((D.erase y).image (fSupport M A)).biUnion id := by
  ext i
  rw [mem_biUnion]
  constructor
  · intro hi
    obtain ⟨x,hx,hne,hix⟩ := fSupport_mem_of_circuit hD hy hi
    exact ⟨_, mem_image_of_mem _ (mem_erase.mpr ⟨hne,hx⟩),hix⟩
  · rintro ⟨s,hs,hi⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨z,hz,hne,hiz⟩ := fSupport_mem_of_circuit hD (mem_erase.mp hx).2 hi
    by_cases hzy : z = y
    · rwa [hzy] at hiz
    · exact (hne (Finset.pairwiseDisjoint_iff.mp hd (mem_erase.mpr ⟨hzy,hz⟩) hx
        ⟨i,mem_inter.mpr ⟨hiz,hi⟩⟩)).elim


/-- Stone's disjoint-support union condition for support sets inside U.
Simplicity is stated as the explicit bound on circuit size. -/
theorem disjointSupportUnion (M : Matroid E) (hE : M.E = Set.univ)
    (U : Finset E) (_hU : M.IsBase (U : Set E))
    (hsimple : ∀ D : Finset E, M.IsCircuit (D : Set E) → 3 ≤ D.card) {m : ℕ}
    (hno : ∀ X : Finset E, X.card = m → M.Indep (X : Set E) →
      ∃ y, y ∈ M.closure (X : Set E) ∧ y ∉ X)
    (𝒜 : Finset (Finset E)) (hcard : 𝒜.card = m)
    (hs : ∀ s ∈ 𝒜, s ⊆ U ∧ s.Nonempty ∧ ∃ x, fSupport M U x = s)
    (hd : (𝒜 : Set (Finset E)).PairwiseDisjoint id) :
    ∃ ℬ ⊆ 𝒜, 2 ≤ ℬ.card ∧ ∃ x, fSupport M U x = ℬ.biUnion id := by
  classical
  obtain ⟨X, he, hinj⟩ := choose_reps (g := fSupport M U) (fun s h => (hs s h).2.2)
  have him : ∀ x ∈ X, fSupport M U x ∈ 𝒜 :=
    fun x hx => he ▸ mem_image_of_mem (fSupport M U) hx
  have hx : X.card = m := by
    rw [← Finset.card_image_of_injOn hinj, he,hcard]
  have hpair : (X : Set E).PairwiseDisjoint (fSupport M U) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro x hxt y hyt h
    exact hinj hxt hyt (Finset.pairwiseDisjoint_iff.mp hd (him _ hxt) (him _ hyt) h)
  have hind := indep_of_supports hE (fun x h => (hs _ (him x h)).2.1) hpair
  obtain ⟨y, hy, hny⟩ := hno X hx hind
  obtain ⟨D, hsub, hD,hyD⟩ := Matroid.exists_isCircuit_of_mem_closure hy hny
  let S := D.toFinset
  have hc : M.IsCircuit (S : Set E) := by simpa [S]
  have hyS : y ∈ S := by simpa [S]
  have hS : S.erase y ⊆ X := by
    intro x hx
    obtain ⟨hne,hxS⟩ := Finset.mem_erase.mp hx
    have hxD : x ∈ D := by simpa [S] using hxS
    exact (Set.mem_insert_iff.mp (hsub hxD)).resolve_left hne
  refine ⟨(S.erase y).image (fSupport M U), ?_, ?_, y, ?_⟩
  · rw [← he]
    exact image_subset_image hS
  · rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hS))]
    have := hsimple S hc
    have := card_erase_add_one hyS
    omega
  · exact support_union_of_circuit hc hyS (fun _ hb _ hc' => hpair (hS hb) (hS hc'))


variable {T : Finset E}

omit [Fintype E] [DecidableEq E] in
theorem fSupport_subset_iff (hE : M.E = Set.univ) (hA : M.IsBase (↑A : Set E))
    (hT : T ⊆ A) {x : E} :
    fSupport M A x ⊆ T ↔ x ∈ M.closure (↑T : Set E) := by
  constructor
  · intro h
    let J := {s : Set E | s ⊆ (A : Set E) ∧ x ∈ M.closure s}
    have hne : J.Nonempty :=
      ⟨A, Set.Subset.rfl, by rw [hA.closure_eq, hE]; trivial⟩
    have hsub : ⋂₀ J ⊆ (T : Set E) := by
      intro i hi
      apply h
      apply mem_fSupport.mpr
      refine ⟨hne.choose_spec.1 (Set.sInter_subset_of_mem hne.choose_spec hi), ?_⟩
      · intro hx
        have hm : (↑A : Set E) \ {i} ∈ J := ⟨Set.sdiff_subset,hx⟩
        exact (Set.sInter_subset_of_mem hm hi).2 rfl
    apply M.closure_subset_closure hsub
    rw [hA.indep.closure_sInter_eq_biInter_closure_of_forall_subset hne (fun s hs => hs.1)]
    exact Set.mem_iInter₂.mpr fun _ hs => hs.2
  · intro hx i hi
    by_contra h
    exact (mem_fSupport.mp hi).2 (M.closure_subset_closure
      (Set.subset_sdiff_singleton (Finset.coe_subset.mpr hT) h) hx)

omit [Fintype E] [DecidableEq E] in
theorem fSupport_restrict (hE : M.E = Set.univ) (hA : M.IsBase (↑A : Set E))
    (hT : T ⊆ A) {x : E} (hx : x ∈ M.closure (↑T : Set E)) :
    fSupport M A x = fSupport M T x := by
  have hsub := (fSupport_subset_iff hE hA hT).mpr hx
  ext i
  constructor
  · intro hi
    refine mem_fSupport.mpr ⟨hsub hi,fun h => (mem_fSupport.mp hi).2 ?_⟩
    exact M.closure_subset_closure (Set.sdiff_subset_sdiff_left (Finset.coe_subset.mpr hT)) h
  · intro hi
    obtain ⟨hiT, hout⟩ := mem_fSupport.mp hi
    refine mem_fSupport.mpr ⟨hT hiT, fun h => hout ?_⟩
    have hI := hA.indep.subset (Set.union_subset (Finset.coe_subset.mpr hT)
      (Set.sdiff_subset (s := (A : Set E)) (t := {i})))
    have hcl : x ∈ M.closure ((↑T : Set E) ∩ ((↑A : Set E) \ {i})) := by
      rw [hI.closure_inter_eq_inter_closure]
      exact ⟨hx,h⟩
    exact M.closure_subset_closure (X := (↑T : Set E) ∩ ((↑A : Set E) \ {i}))
      (Y := (↑T : Set E) \ {i})
      (fun j hj => ⟨hj.1,hj.2.2⟩) hcl

end ProofLab.GeGrowth
