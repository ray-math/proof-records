import ProofLab.GeGrowth.Blocks
import ProofLab.GeGrowth.Selection
import ProofLab.GeGrowth.BinaryGeometry

/-! # The binary instance of the unavoidable flats theorem

Use the support spectrum and the constant-weight binary simplex code.
The threshold is uniform in the size of the ground set.
-/

namespace ProofLab.GeGrowth
open Finset
noncomputable section

/-- Either an independent rank-k flat occurs, or k independent support
vectors generate precisely a projective or affine binary pattern. -/
theorem support_or_free (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ (A : Finset (Fin n)) (M : Matroid (Fin n)),
      N ≤ #A → M.E = Set.univ → M.IsBase (A : Set _) →
      (∀ D : Finset (Fin n), M.IsCircuit (D : Set _) → 3 ≤ D.card) →
      (∃ X : Finset (Fin n), #X = k ∧ M.Indep (X : Set _) ∧ M.closure (X : Set _) = X) ∨
      (∃ pg : Bool, ∃ B : Fin k → Finset (Fin n),
        ∀ t : Finset (Fin k), t.Nonempty → (xorBlock B t).Nonempty ∧ xorBlock B t ⊆ A ∧
          ((∃ x, fSupport M A x = xorBlock B t) ↔ pg = true ∨ Odd t.card)) := by
  classical
  by_contra! hf
  choose n A M hcard hE hbase hsimple hmiss hbad using hf
  let p : ∀ i : ℕ, Finset (Fin (n i)) → Prop :=
    fun i X => ∃ x, fSupport (M i) (A i) x = X
  have hdis (i : ℕ) : DisjointSupportUnion (A i) (p i) k := by
    apply disjointSupportUnion (M i) (hE i) (A i) (hbase i) (hsimple i)
    intro X hc hi
    by_contra! h
    exact hmiss i X hc hi
      (Set.Subset.antisymm h ((M i).subset_closure _ hi.subset_ground))
  have hone (i : ℕ) (x : Fin (n i)) (hx : x ∈ A i) : p i {x} :=
    ⟨x, fSupport_basis (hbase i) hx⟩
  obtain ⟨S,h1,hpos,hreal⟩ := support_spectrum A p (fun i => ⟨i,hcard i⟩) hone
  obtain ⟨D,hD⟩ := finiteSums_central h1 hpos (spectrum_finiteSums A p hpos hreal hdis)
  have hun (r : ℕ) : ∃ s ∈ S, r ≤ s := by
    obtain ⟨s, hs, hlo, -, -⟩ := hD (2*(D+1+r)) (by omega)
    exact ⟨s, hs, by omega⟩
  obtain ⟨t,pg,ht⟩ := simplex_blocks hun k
  obtain ⟨i,T,hT,ht',hocc⟩ := hreal t
  obtain ⟨B, -, hx⟩ := ht _ T ht'
  obtain ⟨X, hX, he⟩ := hbad i pg B
  obtain ⟨hne, hsub, hiff⟩ := hx X hX
  have eq := (hocc _ hsub hne).trans hiff
  rcases he hne (hsub.trans hT) with ⟨hs,hn,heven⟩ | ⟨hn,ho⟩
  · exact (Nat.not_even_iff_odd.mpr ((eq.mp hs).resolve_left hn)) heven
  · obtain ⟨x,hx⟩ := eq.mpr ho
    exact hn x hx

/-- The binary case on finite ground types Fin n. Neither a rank-slice size
bound nor a family-level hypothesis enters this threshold. -/
theorem prime_two_unavoidable (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ (A : Finset (Fin n)) (M : Matroid (Fin n)),
      N ≤ #A → M.E = Set.univ → M.IsBase (A : Set _) →
      (∀ D : Finset (Fin n), M.IsCircuit (D : Set _) → 3 ≤ D.card) → Binary M →
      (∃ X : Finset (Fin n), #X = k ∧ M.Indep (X : Set _) ∧ M.closure (X : Set _) = X) ∨
      (∃ pg : Bool, GeometryFlat M k pg) := by
  obtain ⟨N,hN⟩ := support_or_free k
  refine ⟨N, fun n A M hrank hE hA hs hb => ?_⟩
  rcases hN n A M hrank hE hA hs with h | ⟨pg,B,hB⟩
  · exact Or.inl h
  · exact Or.inr ⟨pg,geometry_of_blocks hE hA hs hb B hB⟩

namespace FlatData.Presentation

variable {M : Type*} {D : FlatData M}

/-- The same convention for identifying a geometric representative with
its isomorphism class as `Presentation.free` for independent flats.
No occurrence of such a flat is postulated. -/
def RecognizesGeometry (P : D.Presentation) : Prop :=
  ∀ (x : M) (k : ℕ) (pg : Bool), GeometryFlat (P.mat x) k pg →
    D.flat (D.model (if pg then .projective else .affine) k) x

/-- The finite binary threshold discharges the fixed-field input. -/
theorem primeTwoFlats (P : D.Presentation) (hr : P.RecognizesGeometry) :
    D.PrimeTwoFlats := by
  intro k _
  obtain ⟨N,hN⟩ := prime_two_unavoidable k
  refine ⟨N, fun x hx hnx => ?_⟩
  obtain ⟨A,ha⟩ := P.bases_nonempty x
  have hA := P.mem_bases.mp ha
  have hcard := P.rank x A hA
  rcases hN _ A (P.mat x) (hnx.trans_eq hcard.symm) (P.ground x) hA (P.simple x)
      ((P.binary_iff x).mp hx) with ⟨X,hk,hi,hc⟩ | ⟨pg,hg⟩
  · exact ⟨.free, hk ▸ P.free x X hi hc⟩
  · exact ⟨_, hr x k pg hg⟩

end FlatData.Presentation

end
end ProofLab.GeGrowth
