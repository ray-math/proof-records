import ProofLab.Erdos1011S8EqN41l7r255j149t1Leaves13
import ProofLab.Erdos1011S8EqN41l7r255j149t1Tree4

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_node20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 5 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    (hpath5 : 1 ≤ x 25)
    (hpath6 : x 36 ≤ 0)
    : False := by
  by_cases hsplit : x 67 ≤ 0
  · exact erdos1011S8EqN41l7r255j149t1_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 67 := by omega
    exact erdos1011S8EqN41l7r255j149t1_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_node21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 5 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    (hpath5 : 1 ≤ x 25)
    (hpath6 : 1 ≤ x 36)
    : False := by
  apply erdos1011S8EqN41l7r255j149t1_leaf26 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_node22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 5 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    (hpath5 : 1 ≤ x 25)
    : False := by
  by_cases hsplit : x 36 ≤ 0
  · exact erdos1011S8EqN41l7r255j149t1_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 36 := by omega
    exact erdos1011S8EqN41l7r255j149t1_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_node23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 5 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    : False := by
  by_cases hsplit : x 25 ≤ 0
  · exact erdos1011S8EqN41l7r255j149t1_node17 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 25 := by omega
    exact erdos1011S8EqN41l7r255j149t1_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr


end ProofLab.Erdos1011N41
