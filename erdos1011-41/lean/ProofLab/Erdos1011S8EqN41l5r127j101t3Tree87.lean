import ProofLab.Erdos1011S8EqN41l5r127j101t3Tree20
import ProofLab.Erdos1011S8EqN41l5r127j101t3Tree76
import ProofLab.Erdos1011S8EqN41l5r127j101t3Tree84
import ProofLab.Erdos1011S8EqN41l5r127j101t3Tree86

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_node348 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : 1 ≤ x 7)
    : False := by
  by_cases hsplit : x 35 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t3_node338 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 35 := by omega
    exact erdos1011S8EqN41l5r127j101t3_node347 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_node349 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t3_node305 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011S8EqN41l5r127j101t3_node348 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_node350 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t3_node82 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011S8EqN41l5r127j101t3_node349 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
