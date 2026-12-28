import ProofLab.Erdos1011S8EqN41l5r127j101t2Leaves56
import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree35
import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree38

namespace ProofLab.Erdos1011N41

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node156 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 3 ≤ 0)
    (hpath1 : 1 ≤ x 35)
    (hpath2 : 1 ≤ x 16)
    (hpath3 : 1 ≤ x 7)
    (hpath4 : 1 ≤ x 14)
    : False := by
  apply erdos1011S8EqN41l5r127j101t2_leaf112 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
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

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node157 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 3 ≤ 0)
    (hpath1 : 1 ≤ x 35)
    (hpath2 : 1 ≤ x 16)
    (hpath3 : 1 ≤ x 7)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t2_node155 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011S8EqN41l5r127j101t2_node156 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node158 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 3 ≤ 0)
    (hpath1 : 1 ≤ x 35)
    (hpath2 : 1 ≤ x 16)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t2_node152 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011S8EqN41l5r127j101t2_node157 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_node159 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 3 ≤ 0)
    (hpath1 : 1 ≤ x 35)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011S8EqN41l5r127j101t2_node143 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011S8EqN41l5r127j101t2_node158 x hrows hbounds hidx hpath0 hpath1 hr


end ProofLab.Erdos1011N41
