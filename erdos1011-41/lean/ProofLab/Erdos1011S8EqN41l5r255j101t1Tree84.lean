import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree63
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree77
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree79
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree82
import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree83

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node336 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : 1 ≤ x 27)
    (hpath4 : 1 ≤ x 14)
    (hpath5 : 1 ≤ x 15)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node328 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node335 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node337 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : 1 ≤ x 27)
    (hpath4 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node317 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node336 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node338 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : 1 ≤ x 27)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node308 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node337 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_node339 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    : False := by
  by_cases hsplit : x 27 ≤ 0
  · exact erdos1011S8EqN41l5r255j101t1_node255 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 27 := by omega
    exact erdos1011S8EqN41l5r255j101t1_node338 x hrows hbounds hidx hpath0 hpath1 hpath2 hr


end ProofLab.Erdos1011N41
