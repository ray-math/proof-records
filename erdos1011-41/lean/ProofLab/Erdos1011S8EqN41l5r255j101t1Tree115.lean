import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree108
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree114
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree44
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree87

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node460 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : 1 ≤ x 7)
    : False := by
  by_cases hsplit : x 35 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node434 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 35 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node459 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node461 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node349 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node460 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node462 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node178 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node461 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
