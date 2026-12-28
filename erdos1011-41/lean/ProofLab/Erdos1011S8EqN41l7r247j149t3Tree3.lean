import ProofLab.Erdos1011S8EqN41l7r247j149t3Leaves2
import ProofLab.Erdos1011S8EqN41l7r247j149t3Tree2

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_node12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 17 ≤ 0)
    (hpath1 : x 16 ≤ 0)
    (hpath2 : x 36 ≤ 0)
    (hpath3 : 1 ≤ x 25)
    (hpath4 : 1 ≤ x 14)
    (hpath5 : x 57 ≤ 0)
    : False := by
  by_cases hsplit : x 67 ≤ 0
  · exact erdos1011S8EqN41l7r247j149t3_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 67 := by omega
    exact erdos1011S8EqN41l7r247j149t3_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_node13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 17 ≤ 0)
    (hpath1 : x 16 ≤ 0)
    (hpath2 : x 36 ≤ 0)
    (hpath3 : 1 ≤ x 25)
    (hpath4 : 1 ≤ x 14)
    (hpath5 : 1 ≤ x 57)
    : False := by
  apply erdos1011S8EqN41l7r247j149t3_leaf5 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_node14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 17 ≤ 0)
    (hpath1 : x 16 ≤ 0)
    (hpath2 : x 36 ≤ 0)
    (hpath3 : 1 ≤ x 25)
    (hpath4 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011S8EqN41l7r247j149t3_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011S8EqN41l7r247j149t3_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_node15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 17 ≤ 0)
    (hpath1 : x 16 ≤ 0)
    (hpath2 : x 36 ≤ 0)
    (hpath3 : 1 ≤ x 25)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011S8EqN41l7r247j149t3_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011S8EqN41l7r247j149t3_node14 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr


end ProofLab.Erdos1011N41
