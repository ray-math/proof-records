import ProofLab.Erdos1011S8EqL5255Leaves3
import ProofLab.Erdos1011S8EqL5255Tree8

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : 1 ≤ x 7)
    (hpath5 : x 36 ≤ 0)
    (hpath6 : x 27 ≤ 0)
    (hpath7 : x 14 ≤ 0)
    : False := by
  by_cases hsplit : x 45 ≤ 0
  · exact erdos1011S8EqL5255_node68 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 45 := by omega
    exact erdos1011S8EqL5255_node71 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : 1 ≤ x 7)
    (hpath5 : x 36 ≤ 0)
    (hpath6 : x 27 ≤ 0)
    (hpath7 : 1 ≤ x 14)
    : False := by
  apply erdos1011S8EqL5255_leaf31 x ?_ hbounds ?_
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
theorem erdos1011S8EqL5255_node74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : 1 ≤ x 7)
    (hpath5 : x 36 ≤ 0)
    (hpath6 : x 27 ≤ 0)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011S8EqL5255_node72 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011S8EqL5255_node73 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : 1 ≤ x 7)
    (hpath5 : x 36 ≤ 0)
    (hpath6 : 1 ≤ x 27)
    (hpath7 : x 45 ≤ 0)
    (hpath8 : x 15 ≤ 0)
    : False := by
  apply erdos1011S8EqL5255_leaf30 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : 1 ≤ x 7)
    (hpath5 : x 36 ≤ 0)
    (hpath6 : 1 ≤ x 27)
    (hpath7 : x 45 ≤ 0)
    (hpath8 : 1 ≤ x 15)
    : False := by
  apply erdos1011S8EqL5255_leaf29 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : 1 ≤ x 7)
    (hpath5 : x 36 ≤ 0)
    (hpath6 : 1 ≤ x 27)
    (hpath7 : x 45 ≤ 0)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011S8EqL5255_node75 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011S8EqL5255_node76 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : 1 ≤ x 7)
    (hpath5 : x 36 ≤ 0)
    (hpath6 : 1 ≤ x 27)
    (hpath7 : 1 ≤ x 45)
    (hpath8 : x 16 ≤ 0)
    : False := by
  apply erdos1011S8EqL5255_leaf28 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5255_node79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 3)
    (hpath1 : x 47 ≤ 0)
    (hpath2 : x 35 ≤ 0)
    (hpath3 : x 17 ≤ 0)
    (hpath4 : 1 ≤ x 7)
    (hpath5 : x 36 ≤ 0)
    (hpath6 : 1 ≤ x 27)
    (hpath7 : 1 ≤ x 45)
    (hpath8 : 1 ≤ x 16)
    : False := by
  apply erdos1011S8EqL5255_leaf27 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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

