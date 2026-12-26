import ProofLab.Erdos1011S8EqL5253Leaves0
import ProofLab.Erdos1011S8EqL5253Leaves1
import ProofLab.Erdos1011S8EqL5253Tree2

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 36)
    (hpath5 : x 15 ≤ 0)
    : False := by
  apply erdos1011S8EqL5253_leaf9 x ?_ hbounds ?_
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
theorem erdos1011S8EqL5253_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 36)
    (hpath5 : 1 ≤ x 15)
    (hpath6 : x 7 ≤ 0)
    : False := by
  apply erdos1011S8EqL5253_leaf8 x ?_ hbounds ?_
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
theorem erdos1011S8EqL5253_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 36)
    (hpath5 : 1 ≤ x 15)
    (hpath6 : 1 ≤ x 7)
    : False := by
  apply erdos1011S8EqL5253_leaf7 x ?_ hbounds ?_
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
theorem erdos1011S8EqL5253_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 36)
    (hpath5 : 1 ≤ x 15)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011S8EqL5253_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011S8EqL5253_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    (hpath4 : 1 ≤ x 36)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011S8EqL5253_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011S8EqL5253_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : x 35 ≤ 0)
    : False := by
  by_cases hsplit : x 36 ≤ 0
  · exact erdos1011S8EqL5253_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 36 := by omega
    exact erdos1011S8EqL5253_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : 1 ≤ x 35)
    (hpath4 : x 16 ≤ 0)
    (hpath5 : x 36 ≤ 0)
    : False := by
  apply erdos1011S8EqL5253_leaf6 x ?_ hbounds ?_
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
theorem erdos1011S8EqL5253_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : 1 ≤ x 27)
    (hpath3 : 1 ≤ x 35)
    (hpath4 : x 16 ≤ 0)
    (hpath5 : 1 ≤ x 36)
    : False := by
  apply erdos1011S8EqL5253_leaf5 x ?_ hbounds ?_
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

