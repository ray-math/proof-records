import ProofLab.Erdos1011S8EqN41l5r253j101t3Leaves0
import ProofLab.Erdos1011S8EqN41l5r253j101t3Tree22
import ProofLab.Erdos1011S8EqN41l5r253j101t3Tree6

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_node92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 7)
    (hpath1 : 1 ≤ x 14)
    : False := by
  apply erdos1011S8EqN41l5r253j101t3_leaf0 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_node93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 7)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t3_node91 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011S8EqN41l5r253j101t3_node92 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_node94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011S8EqN41l5r253j101t3_node24 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011S8EqN41l5r253j101t3_node93 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
