import ProofLab.SymmPlex.Main

/-!
# The claim checked by this package

`symmetric_plexes_elementary_sylow` is Theorem 1 of the paper. The cell `(x, y)` contains the symbol
`x + y`, and a partition is mathlib's `Finpartition` of the set of all cells. The hypotheses say that
4 divides the order of `G`, that `G` has no element of order 4, and that `G` is not a 2-group. That
these are the hypotheses of Theorem 1 is a standard fact which is not proved here.
-/

namespace ProofLab.Claims

theorem symmetric_plexes_elementary_sylow (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h4 : 4 ∣ Fintype.card G) (h2 : ∀ x : G, 4 • x = 0 → 2 • x = 0) (hne : ∃ x : G, 2 • x ≠ 0) :
    ∃ F : Finpartition (Finset.univ : Finset (G × G)),
      ∀ P ∈ F.parts, SymmPlex.IsSymmTwoPlex P :=
  SymmPlex.main G h4 h2 hne

end ProofLab.Claims
