import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree40
import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree95

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node384 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t2_node160 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011S8EqN41l5r127j101t2_node383 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
