module

public import From47
public import Lower

/-!
# Erdős #1011, orders 40–46: assembly over the vendored reduction

The reduction infrastructure is vendored from
prabhavag/erdos-1011-five-colour @ 0eb5c08 (Apache-2.0; see
`vendor/erdos1011/NOTICE`), which extends Kitamura's formalization.
This file is ours: it assembles the exact threshold for `40 ≤ n ≤ 46`
from the vendored reduction, the vendored `s = 7` branch
(`seven_upper_38_79`, which already covers this range), and four
branch bounds for residual sizes `s = 8, 9, 10, 11` supplied as
hypotheses. Those four hypotheses are exactly what our coupled
pricing / rainbow / structured-MILP certificates must discharge;
until they are formalized this theorem is conditional and must not
be quoted as a completed proof for `40 ≤ n ≤ 46`.
-/

@[expose] public section

namespace Erdos1011.Five

open SimpleGraph

/-- A residual-size branch bound in the shape produced by the vendored
reduction: every extremal representative with residual size `s` has at
most the target number of edges. -/
def ResidualBranchBound (n s : ℕ) : Prop :=
  ∀ {H : SimpleGraph (Fin n)} {u v : Fin n},
    HighExtremal 5 n H → H.Adj u v →
    (∀ K a b, (K, (a, b)) ∈ HighExtremalEdgePairs 5 n →
      degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v))) →
    DistinctSupportsOn H u v (edgeSideASet H u v) →
    DistinctSupportsOn H u v (edgeSideBSet H u v) →
    (residualSet H u v).ncard = s →
    edgeCount H ≤ (n - 6) ^ 2 / 4 + 5

/-- Conditional exact threshold for `40 ≤ n ≤ 46`, assuming the four
residual branch bounds `s = 8, 9, 10, 11`. The `s = 7` branch and the
reduction itself are the vendored theorems. -/
theorem exact_40_46_of_branches {n : ℕ} (hn : 40 ≤ n) (hn' : n ≤ 46)
    (h8 : ResidualBranchBound n 8) (h9 : ResidualBranchBound n 9)
    (h10 : ResidualBranchBound n 10) (h11 : ResidualBranchBound n 11) :
    IsLeast (thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) := by
  apply (isLeast_iff_edge_bound (n := n) (by omega)).2
  intro G ht hχ
  change edgeCount G ≤ _
  by_contra! hbad
  obtain ⟨H, u, v, hH, huv, hD, hA, hB, hlo, hhi, hlarge⟩ :=
    exists_residual_seven_to_eleven_of_counterexample (G := G) ⟨ht, hχ⟩ hbad
  interval_cases hs : (residualSet H u v).ncard
  · exact hlarge.not_ge
      (Extension.seven_upper_38_79 (by omega) (by omega) hH huv hD hA hB hs)
  · exact hlarge.not_ge (h8 hH huv hD hA hB hs)
  · exact hlarge.not_ge (h9 hH huv hD hA hB hs)
  · exact hlarge.not_ge (h10 hH huv hD hA hB hs)
  · exact hlarge.not_ge (h11 hH huv hD hA hB hs)

/-- The `s = 11` branch is discharged by the degree-average bound:
`4 * edgeCount ≤ n * (n - 11)`, and `n * (n - 11) < 4 * (target + 1)`
for `40 ≤ n ≤ 46`. -/
theorem eleven_branch {n : ℕ} (hn : 40 ≤ n) (hn' : n ≤ 46) :
    ResidualBranchBound n 11 := by
  intro H u v hH huv hD _hA _hB hs
  classical
  have partition := degreeSumPair_add_residual_ncard_eq_n hH.1.1 huv
  have average := four_mul_edgeCount_le_of_high_extremal_edge hH hD
  have hdeg : degreeSumPair (H, (u, v)) = n - 11 := by omega
  rw [hdeg] at average
  interval_cases n <;> omega

/-- Conditional exact threshold for `40 ≤ n ≤ 46`, assuming only the
three residual branch bounds `s = 8, 9, 10` that our certificates must
discharge. The `s = 7` and `s = 11` branches are proved. -/
theorem exact_40_46_of_branches_8_9_10 {n : ℕ} (hn : 40 ≤ n) (hn' : n ≤ 46)
    (h8 : ResidualBranchBound n 8) (h9 : ResidualBranchBound n 9)
    (h10 : ResidualBranchBound n 10) :
    IsLeast (thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) :=
  exact_40_46_of_branches hn hn' h8 h9 h10 (eleven_branch hn hn')

end Erdos1011.Five

#print axioms Erdos1011.Five.exact_40_46_of_branches_8_9_10
