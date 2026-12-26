import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Leaves5
import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Tree1
import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Tree2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : x 293 ≤ 0)
    (hpath2 : x 232 ≤ 0)
    (hpath3 : x 230 ≤ 0)
    (hpath4 : x 260 ≤ 0)
    (hpath5 : x 294 ≤ 0)
    (hpath6 : 1 ≤ x 200)
    (hpath7 : 1 ≤ x 201)
    (hpath8 : 1 ≤ x 212)
    (hpath9 : 1 ≤ x 216)
    : False := by
  by_cases hsplit : x 244 ≤ 0
  · exact erdos1011_lp_s8l5_R63J37t3_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 244 := by omega
    exact erdos1011_lp_s8l5_R63J37t3_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : x 293 ≤ 0)
    (hpath2 : x 232 ≤ 0)
    (hpath3 : x 230 ≤ 0)
    (hpath4 : x 260 ≤ 0)
    (hpath5 : x 294 ≤ 0)
    (hpath6 : 1 ≤ x 200)
    (hpath7 : 1 ≤ x 201)
    (hpath8 : 1 ≤ x 212)
    : False := by
  by_cases hsplit : x 216 ≤ 0
  · exact erdos1011_lp_s8l5_R63J37t3_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 216 := by omega
    exact erdos1011_lp_s8l5_R63J37t3_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : x 293 ≤ 0)
    (hpath2 : x 232 ≤ 0)
    (hpath3 : x 230 ≤ 0)
    (hpath4 : x 260 ≤ 0)
    (hpath5 : x 294 ≤ 0)
    (hpath6 : 1 ≤ x 200)
    (hpath7 : 1 ≤ x 201)
    : False := by
  by_cases hsplit : x 212 ≤ 0
  · exact erdos1011_lp_s8l5_R63J37t3_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 212 := by omega
    exact erdos1011_lp_s8l5_R63J37t3_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : x 293 ≤ 0)
    (hpath2 : x 232 ≤ 0)
    (hpath3 : x 230 ≤ 0)
    (hpath4 : x 260 ≤ 0)
    (hpath5 : x 294 ≤ 0)
    (hpath6 : 1 ≤ x 200)
    : False := by
  by_cases hsplit : x 201 ≤ 0
  · exact erdos1011_lp_s8l5_R63J37t3_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 201 := by omega
    exact erdos1011_lp_s8l5_R63J37t3_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : x 293 ≤ 0)
    (hpath2 : x 232 ≤ 0)
    (hpath3 : x 230 ≤ 0)
    (hpath4 : x 260 ≤ 0)
    (hpath5 : x 294 ≤ 0)
    : False := by
  by_cases hsplit : x 200 ≤ 0
  · exact erdos1011_lp_s8l5_R63J37t3_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 200 := by omega
    exact erdos1011_lp_s8l5_R63J37t3_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : x 293 ≤ 0)
    (hpath2 : x 232 ≤ 0)
    (hpath3 : x 230 ≤ 0)
    (hpath4 : x 260 ≤ 0)
    (hpath5 : 1 ≤ x 294)
    : False := by
  apply erdos1011_lp_s8l5_R63J37t3_leaf21 x ?_ hbounds ?_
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
theorem erdos1011_lp_s8l5_R63J37t3_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : x 293 ≤ 0)
    (hpath2 : x 232 ≤ 0)
    (hpath3 : x 230 ≤ 0)
    (hpath4 : x 260 ≤ 0)
    : False := by
  by_cases hsplit : x 294 ≤ 0
  · exact erdos1011_lp_s8l5_R63J37t3_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 294 := by omega
    exact erdos1011_lp_s8l5_R63J37t3_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : x 293 ≤ 0)
    (hpath2 : x 232 ≤ 0)
    (hpath3 : x 230 ≤ 0)
    (hpath4 : 1 ≤ x 260)
    : False := by
  apply erdos1011_lp_s8l5_R63J37t3_leaf20 x ?_ hbounds ?_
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

