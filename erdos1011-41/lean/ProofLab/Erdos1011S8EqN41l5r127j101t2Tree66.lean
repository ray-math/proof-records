import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree60
import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree63
import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree64
import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree65

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node264 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : x 14 ≤ 0)
    (hpath4 : x 35 ≤ 0)
    (hpath5 : 1 ≤ x 27)
    (hpath6 : 1 ≤ x 36)
    (hpath7 : 1 ≤ x 57)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t2_node262 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011S8EqN41l5r127j101t2_node263 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node265 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : x 14 ≤ 0)
    (hpath4 : x 35 ≤ 0)
    (hpath5 : 1 ≤ x 27)
    (hpath6 : 1 ≤ x 36)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t2_node259 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011S8EqN41l5r127j101t2_node264 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node266 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : x 14 ≤ 0)
    (hpath4 : x 35 ≤ 0)
    (hpath5 : 1 ≤ x 27)
    : False := by
  by_cases hsplit : x 36 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t2_node254 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 36 := by omega
    exact erdos1011S8EqN41l5r127j101t2_node265 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node267 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : x 14 ≤ 0)
    (hpath4 : x 35 ≤ 0)
    : False := by
  by_cases hsplit : x 27 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t2_node243 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 27 := by omega
    exact erdos1011S8EqN41l5r127j101t2_node266 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr


end ProofLab.Erdos1011N41
