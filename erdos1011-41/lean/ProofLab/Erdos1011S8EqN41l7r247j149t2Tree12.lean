import ProofLab.Erdos1011S8EqN41l7r247j149t2Tree11

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_node48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011S8EqN41l7r247j149t2_node46 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011S8EqN41l7r247j149t2_node47 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
