import ProofLab.Erdos1011S8EqN41l5r253j101t2Tree33
import ProofLab.Erdos1011S8EqN41l5r253j101t2Tree36
import ProofLab.Erdos1011S8EqN41l5r253j101t2Tree37
import ProofLab.Erdos1011S8EqN41l5r253j101t2Tree38

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_node156 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 7)
    (hpath1 : 1 ≤ x 35)
    (hpath2 : 1 ≤ x 16)
    (hpath3 : 1 ≤ x 27)
    : False := by
  by_cases hsplit : x 36 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t2_node154 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 36 := by omega
    exact erdos1011S8EqN41l5r253j101t2_node155 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_node157 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 7)
    (hpath1 : 1 ≤ x 35)
    (hpath2 : 1 ≤ x 16)
    : False := by
  by_cases hsplit : x 27 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t2_node149 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 27 := by omega
    exact erdos1011S8EqN41l5r253j101t2_node156 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_node158 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 7)
    (hpath1 : 1 ≤ x 35)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t2_node144 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011S8EqN41l5r253j101t2_node157 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_node159 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 7)
    : False := by
  by_cases hsplit : x 35 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t2_node133 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 35 := by omega
    exact erdos1011S8EqN41l5r253j101t2_node158 x hrows hbounds hidx hpath0 hr


end ProofLab.Erdos1011N41
