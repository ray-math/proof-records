import ProofLab.Erdos1011S8EqN41l7r255j149t1Tree18
import ProofLab.Erdos1011S8EqN41l7r255j149t1Tree7

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_node76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 5 ≤ 0
  · exact erdos1011S8EqN41l7r255j149t1_node30 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 5 := by omega
    exact erdos1011S8EqN41l7r255j149t1_node75 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
