import ProofLab.Erdos1011S8EqL5255Tree15
import ProofLab.Erdos1011S8EqL5255Tree16
import ProofLab.Erdos1011S8EqL5255Tree6

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node136 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : 1 ≤ x 47)
    : False := by
  by_cases hsplit : x 17 ≤ 0
  · exact erdos1011S8EqL5255_node134 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 17 := by omega
    exact erdos1011S8EqL5255_node135 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node137 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 47 ≤ 0
  · exact erdos1011S8EqL5255_node121 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 47 := by omega
    exact erdos1011S8EqL5255_node136 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node138 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011S8EqL5255_node52 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011S8EqL5255_node137 x hrows hbounds hidx hr

