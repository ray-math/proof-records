import ProofLab.Erdos1011S8EqL7255Leaves1
import ProofLab.Erdos1011S8EqL7255Tree2

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 25 ≤ 0)
    (hpath4 : 1 ≤ x 26)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011S8EqL7255_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011S8EqL7255_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : x 25 ≤ 0)
    : False := by
  by_cases hsplit : x 26 ≤ 0
  · exact erdos1011S8EqL7255_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 26 := by omega
    exact erdos1011S8EqL7255_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : 1 ≤ x 25)
    (hpath4 : x 3 ≤ 0)
    : False := by
  apply erdos1011S8EqL7255_leaf12 x ?_ hbounds ?_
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
theorem erdos1011S8EqL7255_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : 1 ≤ x 25)
    (hpath4 : 1 ≤ x 3)
    : False := by
  apply erdos1011S8EqL7255_leaf11 x ?_ hbounds ?_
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
theorem erdos1011S8EqL7255_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : x 16 ≤ 0)
    (hpath3 : 1 ≤ x 25)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011S8EqL7255_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011S8EqL7255_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : x 16 ≤ 0)
    : False := by
  by_cases hsplit : x 25 ≤ 0
  · exact erdos1011S8EqL7255_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 25 := by omega
    exact erdos1011S8EqL7255_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : x 14 ≤ 0)
    (hpath2 : 1 ≤ x 16)
    : False := by
  apply erdos1011S8EqL7255_leaf10 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2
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

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : x 14 ≤ 0)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011S8EqL7255_node29 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011S8EqL7255_node30 x hrows hbounds hidx hpath0 hpath1 hr

