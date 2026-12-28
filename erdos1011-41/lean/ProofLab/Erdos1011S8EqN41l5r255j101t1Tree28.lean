import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree23
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree25
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree26
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree27

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node112 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 3 ≤ 0)
    (hpath1 : 1 ≤ x 7)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 36 ≤ 0)
    (hpath4 : 1 ≤ x 14)
    (hpath5 : 1 ≤ x 15)
    (hpath6 : 1 ≤ x 16)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node110 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node111 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node113 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 3 ≤ 0)
    (hpath1 : 1 ≤ x 7)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 36 ≤ 0)
    (hpath4 : 1 ≤ x 14)
    (hpath5 : 1 ≤ x 15)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node107 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node112 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node114 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 3 ≤ 0)
    (hpath1 : 1 ≤ x 7)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 36 ≤ 0)
    (hpath4 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node102 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node113 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node115 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 3 ≤ 0)
    (hpath1 : 1 ≤ x 7)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 36 ≤ 0)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node93 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node114 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr


end ProofLab.Erdos1011N41
