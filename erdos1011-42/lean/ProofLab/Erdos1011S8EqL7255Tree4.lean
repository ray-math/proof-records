import ProofLab.Erdos1011S8EqL7255Leaves0
import ProofLab.Erdos1011S8EqL7255Leaves1

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 3 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    (hpath5 : x 25 ≤ 0)
    : False := by
  apply erdos1011S8EqL7255_leaf9 x ?_ hbounds ?_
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
theorem erdos1011S8EqL7255_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 3 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    (hpath5 : 1 ≤ x 25)
    (hpath6 : x 37 ≤ 0)
    : False := by
  apply erdos1011S8EqL7255_leaf8 x ?_ hbounds ?_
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
theorem erdos1011S8EqL7255_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 3 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    (hpath5 : 1 ≤ x 25)
    (hpath6 : 1 ≤ x 37)
    : False := by
  apply erdos1011S8EqL7255_leaf7 x ?_ hbounds ?_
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
theorem erdos1011S8EqL7255_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 3 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    (hpath5 : 1 ≤ x 25)
    : False := by
  by_cases hsplit : x 37 ≤ 0
  · exact erdos1011S8EqL7255_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 37 := by omega
    exact erdos1011S8EqL7255_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 3 ≤ 0)
    (hpath4 : x 57 ≤ 0)
    : False := by
  by_cases hsplit : x 25 ≤ 0
  · exact erdos1011S8EqL7255_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 25 := by omega
    exact erdos1011S8EqL7255_node35 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 3 ≤ 0)
    (hpath4 : 1 ≤ x 57)
    : False := by
  apply erdos1011S8EqL7255_leaf6 x ?_ hbounds ?_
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
theorem erdos1011S8EqL7255_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 3 ≤ 0)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011S8EqL7255_node36 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011S8EqL7255_node37 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : 1 ≤ x 3)
    (hpath4 : x 17 ≤ 0)
    (hpath5 : x 25 ≤ 0)
    (hpath6 : x 26 ≤ 0)
    : False := by
  apply erdos1011S8EqL7255_leaf5 x ?_ hbounds ?_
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

