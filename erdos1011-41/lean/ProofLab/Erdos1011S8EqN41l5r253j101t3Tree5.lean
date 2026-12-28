import ProofLab.Erdos1011S8EqN41l5r253j101t3Leaves17
import ProofLab.Erdos1011S8EqN41l5r253j101t3Tree0
import ProofLab.Erdos1011S8EqN41l5r253j101t3Tree2
import ProofLab.Erdos1011S8EqN41l5r253j101t3Tree4

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_node20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 7 ≤ 0)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : 1 ≤ x 35)
    : False := by
  by_cases hsplit : x 36 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t3_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 36 := by omega
    exact erdos1011S8EqN41l5r253j101t3_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_node21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 7 ≤ 0)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    : False := by
  by_cases hsplit : x 35 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t3_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 35 := by omega
    exact erdos1011S8EqN41l5r253j101t3_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_node22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 7 ≤ 0)
    (hpath1 : x 14 ≤ 0)
    : False := by
  by_cases hsplit : x 27 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t3_node0 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 27 := by omega
    exact erdos1011S8EqN41l5r253j101t3_node21 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_node23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 7 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    : False := by
  apply erdos1011S8EqN41l5r253j101t3_leaf35 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide


end ProofLab.Erdos1011N41
