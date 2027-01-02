import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Reference definition

This file uses mathlib only. `verification/Challenge.lean` states Theorem 1 with this definition, and
`verification/check.py` compares it with the definition used in the proof.
-/

namespace ProofLab.SymmPlex

/-- The cell `(x, y)` of the addition table contains the symbol `x + y`. A set `P` of cells is a
symmetric 2-plex if it is closed under transposition and has exactly two cells in each row, in each
column and with each symbol. -/
def IsSymmTwoPlex {G : Type} [AddCommGroup G] [DecidableEq G] (P : Finset (G × G)) : Prop :=
  (∀ x y, (x, y) ∈ P → (y, x) ∈ P) ∧
  (∀ x, (P.filter fun p => p.1 = x).card = 2) ∧
  (∀ y, (P.filter fun p => p.2 = y).card = 2) ∧
  ∀ s, (P.filter fun p => p.1 + p.2 = s).card = 2

end ProofLab.SymmPlex
