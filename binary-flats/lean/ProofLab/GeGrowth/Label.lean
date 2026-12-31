import ProofLab.GeGrowth.Matroid

/-! # A finite catalogue of labelled flats with an ordered distinguished basis -/

namespace ProofLab.GeGrowth
open Finset

/-- No choice of a total ordering on the ambient ground set is required. -/
structure Label (L d : ℕ) where
  h : Fin (L + 1)
  N : Matroid (Fin h)
  mark : Fin d → Fin h

namespace Label
variable {L d : ℕ} (T : Label L d)

def anchor := univ.image T.mark

/-- A labelling of the ambient closure of x with distinguished indices mark.
The support coordinates are read separately, so these fields do not involve
probabilities, rates, or a target representation. -/
structure Copy {V : Type} (M : Matroid V) (x : Fin d → V) where
  f : Fin T.h → V
  inj : Function.Injective f
  ground : T.N.E = Set.univ
  base : T.N.IsBase (T.anchor : Set (Fin T.h))
  mark_inj : Function.Injective T.mark
  at_mark : ∀ j, f (T.mark j) = x j
  circ : ∀ D : Finset (Fin T.h), T.N.IsCircuit (D : Set (Fin T.h)) →
    M.IsCircuit (f '' (D : Set (Fin T.h)))
  span : ∀ S : Finset (Fin T.h), T.N.IsBase (S : Set (Fin T.h)) →
    M.closure (f '' (S : Set (Fin T.h))) = Set.range f
  indep : ∀ S : Finset (Fin T.h),
    T.N.Indep (S : Set (Fin T.h)) ↔ M.Indep (f '' (S : Set (Fin T.h)))

end Label
end ProofLab.GeGrowth
