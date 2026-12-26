import ProofLab.Erdos1011S8EqL5253Leaves1
import ProofLab.Erdos1011S8EqL5253Tree1

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 27 ≤ 0)
    : False := by
  by_cases hsplit : x 37 ≤ 0
  · exact erdos1011S8EqL5253_node14 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 37 := by omega
    exact erdos1011S8EqL5253_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : x 36 ≤ 0)
    (hpath5 : x 3 ≤ 0)
    : False := by
  apply erdos1011S8EqL5253_leaf13 x ?_ hbounds ?_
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
theorem erdos1011S8EqL5253_node18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : x 36 ≤ 0)
    (hpath5 : 1 ≤ x 3)
    (hpath6 : x 57 ≤ 0)
    : False := by
  apply erdos1011S8EqL5253_leaf12 x ?_ hbounds ?_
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
theorem erdos1011S8EqL5253_node19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : x 36 ≤ 0)
    (hpath5 : 1 ≤ x 3)
    (hpath6 : 1 ≤ x 57)
    (hpath7 : x 46 ≤ 0)
    : False := by
  apply erdos1011S8EqL5253_leaf11 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : x 36 ≤ 0)
    (hpath5 : 1 ≤ x 3)
    (hpath6 : 1 ≤ x 57)
    (hpath7 : 1 ≤ x 46)
    : False := by
  apply erdos1011S8EqL5253_leaf10 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : x 36 ≤ 0)
    (hpath5 : 1 ≤ x 3)
    (hpath6 : 1 ≤ x 57)
    : False := by
  by_cases hsplit : x 46 ≤ 0
  · exact erdos1011S8EqL5253_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 46 := by omega
    exact erdos1011S8EqL5253_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : x 36 ≤ 0)
    (hpath5 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011S8EqL5253_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011S8EqL5253_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : x 36 ≤ 0)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011S8EqL5253_node17 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011S8EqL5253_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

