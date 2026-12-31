import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting independent ordered tuples in a bounded-flat matroid -/

namespace ProofLab.GeGrowth

open Finset

variable {V : Type*} [Fintype V] {M : Matroid V} {d L : ℕ} {R : Finset V}

/-- An upper bound on the closures of independent d-sets applies to
every smaller independent set, provided the ambient rank is at least d. -/
theorem closure_bound_of_rank {B : Set V} (hB : M.IsBase B) (hd : d ≤ B.ncard)
    (hsize : ∀ X : Set V, M.Indep X → X.ncard = d → (M.closure X).ncard ≤ L) :
    ∀ X : Set V, M.Indep X → X.ncard ≤ d → (M.closure X).ncard ≤ L := by
  intro X hX hc
  obtain ⟨B',hB',hsub⟩ := hX.exists_isBase_superset
  obtain ⟨Y,hXY,hYB',hY⟩ := Set.exists_subsuperset_card_eq hsub hc
    (hd.trans (hB.ncard_eq_ncard_of_isBase hB').le)
  exact (Set.ncard_le_ncard (M.closure_subset_closure hXY)).trans
    (hsize Y (hB'.indep.subset hYB') hY)

/-- At each step there are at least `#R - L` points of R outside the
closure of the current tuple. The subtraction is truncated at zero. -/
theorem greedy_tuples (hg : M.E = Set.univ)
    (hsize : ∀ X : Set V, M.Indep X → X.ncard ≤ d → (M.closure X).ncard ≤ L) :
    ∃ X : Finset (Fin d → V), (#R - L)^d ≤ #X ∧
      ∀ x ∈ X, Function.Injective x ∧ M.Indep (Set.range x) ∧ ∀ j, x j ∈ R := by
  classical
  induction d with
  | zero =>
    refine ⟨{Fin.elim0},by simp,?_⟩
    intro x _
    exact ⟨Function.injective_of_subsingleton _, by rw [Set.range_eq_empty]; exact M.empty_indep,
      fun j => Fin.elim0 j⟩
  | succ d ih =>
    obtain ⟨X,hX,hgood⟩ := ih (fun S hS h => hsize S hS (by omega))
    let ext : (Fin d → V) → Finset V := fun x => R \ (M.closure (Set.range x)).toFinset
    let join : (Σ _ : Fin d → V, V) → Fin (d+1) → V := fun p => Fin.cons p.2 p.1
    have inj : Function.Injective join := by
      rintro ⟨x,v⟩ ⟨y,w⟩ h
      obtain ⟨rfl,rfl⟩ := Fin.cons_inj.mp h
      rfl
    refine ⟨(X.sigma ext).image join, ?_, ?_⟩
    · rw [card_image_of_injective _ inj, card_sigma, pow_succ]
      calc
        _ ≤ #X * (#R - L) := Nat.mul_le_mul_right _ hX
        _ = ∑ _ ∈ X, (#R - L) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hinj,hi,_⟩ := hgood x hx
          have hcard : (Set.range x).ncard ≤ d+1 := by
            rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
            omega
          have hbound := hsize _ hi hcard
          have hbad : #(M.closure (Set.range x)).toFinset ≤ L := by
            rw [Set.ncard_eq_toFinset_card] at hbound
            simpa only [Set.toFinite_toFinset] using hbound
          exact (Nat.sub_le_sub_left hbad _).trans (le_card_sdiff _ _)
    · intro z hz
      obtain ⟨⟨x,v⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hv⟩ := mem_sigma.mp hp
      obtain ⟨hinj,hi,hmem⟩ := hgood x hx
      obtain ⟨hvR,hvc⟩ := mem_sdiff.mp hv
      have hnot : v ∉ M.closure (Set.range x) := fun h => hvc (Set.mem_toFinset.mpr h)
      have hvx : v ∉ Set.range x := fun h => hnot (M.subset_closure _ hi.subset_ground h)
      change Function.Injective (Fin.cons v x) ∧ M.Indep (Set.range (Fin.cons v x)) ∧
        ∀ j, (Fin.cons v x : Fin (d+1) → V) j ∈ R
      refine ⟨Fin.cons_injective_iff.mpr ⟨hvx,hinj⟩,?_,?_⟩
      · rw [Fin.range_cons]
        exact (hi.insert_indep_iff_of_notMem hvx).mpr ⟨by rw [hg]; trivial,hnot⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact hvR
        | succ j => exact hmem j

/-- Version requiring the flat-size bound only at rank d. -/
theorem greedy_tuples_of_rank (hg : M.E = Set.univ) {B : Set V}
    (hB : M.IsBase B) (hd : d ≤ B.ncard)
    (hsize : ∀ X : Set V, M.Indep X → X.ncard = d → (M.closure X).ncard ≤ L) :
    ∃ X : Finset (Fin d → V), (#R - L)^d ≤ #X ∧
      ∀ x ∈ X, Function.Injective x ∧ M.Indep (Set.range x) ∧ ∀ j, x j ∈ R :=
  greedy_tuples hg (closure_bound_of_rank hB hd hsize)

end ProofLab.GeGrowth
