import ProofLab.Erdos1011S8EqN41l5r127j101t3Leaves37
import ProofLab.Erdos1011S8EqN41l5r127j101t3Tree37
import ProofLab.Erdos1011S8EqN41l5r127j101t3Tree48

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_node196 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 45)
    (hpath5 : x 27 ≤ 0)
    (hpath6 : 1 ≤ x 36)
    (hpath7 : x 37 ≤ 0)
    (hpath8 : x 14 ≤ 0)
    (hpath9 : x 47 ≤ 0)
    (hpath10 : x 15 ≤ 0)
    (hpath11 : x 57 ≤ 0)
    (hpath12 : x 67 ≤ 0)
    (hpath13 : x 16 ≤ 0)
    (hpath14 : 1 ≤ x 2420)
    (hpath15 : x 2534 ≤ 0)
    : False := by
  by_cases hsplit : x 2532 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t3_node194 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 2532 := by omega
    exact erdos1011S8EqN41l5r127j101t3_node195 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_node197 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 45)
    (hpath5 : x 27 ≤ 0)
    (hpath6 : 1 ≤ x 36)
    (hpath7 : x 37 ≤ 0)
    (hpath8 : x 14 ≤ 0)
    (hpath9 : x 47 ≤ 0)
    (hpath10 : x 15 ≤ 0)
    (hpath11 : x 57 ≤ 0)
    (hpath12 : x 67 ≤ 0)
    (hpath13 : x 16 ≤ 0)
    (hpath14 : 1 ≤ x 2420)
    (hpath15 : 1 ≤ x 2534)
    : False := by
  apply erdos1011S8EqN41l5r127j101t3_leaf74 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_node198 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 45)
    (hpath5 : x 27 ≤ 0)
    (hpath6 : 1 ≤ x 36)
    (hpath7 : x 37 ≤ 0)
    (hpath8 : x 14 ≤ 0)
    (hpath9 : x 47 ≤ 0)
    (hpath10 : x 15 ≤ 0)
    (hpath11 : x 57 ≤ 0)
    (hpath12 : x 67 ≤ 0)
    (hpath13 : x 16 ≤ 0)
    (hpath14 : 1 ≤ x 2420)
    : False := by
  by_cases hsplit : x 2534 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t3_node196 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 2534 := by omega
    exact erdos1011S8EqN41l5r127j101t3_node197 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_node199 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 7 ≤ 0)
    (hpath2 : x 17 ≤ 0)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 45)
    (hpath5 : x 27 ≤ 0)
    (hpath6 : 1 ≤ x 36)
    (hpath7 : x 37 ≤ 0)
    (hpath8 : x 14 ≤ 0)
    (hpath9 : x 47 ≤ 0)
    (hpath10 : x 15 ≤ 0)
    (hpath11 : x 57 ≤ 0)
    (hpath12 : x 67 ≤ 0)
    (hpath13 : x 16 ≤ 0)
    : False := by
  by_cases hsplit : x 2420 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t3_node149 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 2420 := by omega
    exact erdos1011S8EqN41l5r127j101t3_node198 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr


end ProofLab.Erdos1011N41
