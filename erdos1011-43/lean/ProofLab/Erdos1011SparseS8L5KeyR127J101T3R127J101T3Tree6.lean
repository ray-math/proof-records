import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Leaves1
import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Leaves2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_node48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : x 204 ≤ 0)
    : False := by
  apply erdos1011_lp_s8l5_R127J101t3_leaf9 x ?_ hbounds ?_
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
theorem erdos1011_lp_s8l5_R127J101t3_node49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 204)
    (hpath5 : x 216 ≤ 0)
    : False := by
  apply erdos1011_lp_s8l5_R127J101t3_leaf8 x ?_ hbounds ?_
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
theorem erdos1011_lp_s8l5_R127J101t3_node50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 204)
    (hpath5 : 1 ≤ x 216)
    (hpath6 : x 260 ≤ 0)
    : False := by
  apply erdos1011_lp_s8l5_R127J101t3_leaf7 x ?_ hbounds ?_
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
theorem erdos1011_lp_s8l5_R127J101t3_node51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 204)
    (hpath5 : 1 ≤ x 216)
    (hpath6 : 1 ≤ x 260)
    : False := by
  apply erdos1011_lp_s8l5_R127J101t3_leaf6 x ?_ hbounds ?_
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
theorem erdos1011_lp_s8l5_R127J101t3_node52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 204)
    (hpath5 : 1 ≤ x 216)
    : False := by
  by_cases hsplit : x 260 ≤ 0
  · exact erdos1011_lp_s8l5_R127J101t3_node50 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 260 := by omega
    exact erdos1011_lp_s8l5_R127J101t3_node51 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_node53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 204)
    : False := by
  by_cases hsplit : x 216 ≤ 0
  · exact erdos1011_lp_s8l5_R127J101t3_node49 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 216 := by omega
    exact erdos1011_lp_s8l5_R127J101t3_node52 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_node54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : x 232 ≤ 0)
    : False := by
  by_cases hsplit : x 204 ≤ 0
  · exact erdos1011_lp_s8l5_R127J101t3_node48 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 204 := by omega
    exact erdos1011_lp_s8l5_R127J101t3_node53 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_node55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 232)
    (hpath4 : x 292 ≤ 0)
    : False := by
  apply erdos1011_lp_s8l5_R127J101t3_leaf5 x ?_ hbounds ?_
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

