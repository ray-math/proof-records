import ProofLab.Erdos1011S8EqN41l5r253j101t2Tree15
import ProofLab.Erdos1011S8EqN41l5r253j101t2Tree39

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_node160 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t2_node62 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011S8EqN41l5r253j101t2_node159 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
