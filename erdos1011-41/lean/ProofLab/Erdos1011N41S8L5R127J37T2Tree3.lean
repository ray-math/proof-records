import ProofLab.Erdos1011N41S8L5R127J37T2Leaves16
import ProofLab.Erdos1011N41S8L5R127J37T2Leaves17
import ProofLab.Erdos1011N41S8L5R127J37T2Tree0
import ProofLab.Erdos1011N41S8L5R127J37T2Tree1
import ProofLab.Erdos1011N41S8L5R127J37T2Tree2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 174 ≤ 0)
    (hpath1 : x 196 ≤ 0)
    (hpath2 : x 229 ≤ 0)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 182)
    (hpath5 : 1 ≤ x 204)
    (hpath6 : 1 ≤ x 244)
    (hpath7 : 1 ≤ x 180)
    : False := by
  apply erdos1011_lp_n41_s8l5_R127J37t2_leaf34 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s8l5_R127J37t2_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 174 ≤ 0)
    (hpath1 : x 196 ≤ 0)
    (hpath2 : x 229 ≤ 0)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 182)
    (hpath5 : 1 ≤ x 204)
    (hpath6 : 1 ≤ x 244)
    : False := by
  by_cases hsplit : x 180 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R127J37t2_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 180 := by omega
    exact erdos1011_lp_n41_s8l5_R127J37t2_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 174 ≤ 0)
    (hpath1 : x 196 ≤ 0)
    (hpath2 : x 229 ≤ 0)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 182)
    (hpath5 : 1 ≤ x 204)
    : False := by
  by_cases hsplit : x 244 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R127J37t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 244 := by omega
    exact erdos1011_lp_n41_s8l5_R127J37t2_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 174 ≤ 0)
    (hpath1 : x 196 ≤ 0)
    (hpath2 : x 229 ≤ 0)
    (hpath3 : x 232 ≤ 0)
    (hpath4 : 1 ≤ x 182)
    : False := by
  by_cases hsplit : x 204 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R127J37t2_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 204 := by omega
    exact erdos1011_lp_n41_s8l5_R127J37t2_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 174 ≤ 0)
    (hpath1 : x 196 ≤ 0)
    (hpath2 : x 229 ≤ 0)
    (hpath3 : x 232 ≤ 0)
    : False := by
  by_cases hsplit : x 182 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R127J37t2_node0 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 182 := by omega
    exact erdos1011_lp_n41_s8l5_R127J37t2_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 174 ≤ 0)
    (hpath1 : x 196 ≤ 0)
    (hpath2 : x 229 ≤ 0)
    (hpath3 : 1 ≤ x 232)
    : False := by
  apply erdos1011_lp_n41_s8l5_R127J37t2_leaf33 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
    · exact hrows r hbase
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 174 ≤ 0)
    (hpath1 : x 196 ≤ 0)
    (hpath2 : x 229 ≤ 0)
    : False := by
  by_cases hsplit : x 232 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R127J37t2_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 232 := by omega
    exact erdos1011_lp_n41_s8l5_R127J37t2_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 174 ≤ 0)
    (hpath1 : x 196 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : x 244 ≤ 0)
    (hpath4 : x 204 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_s8l5_R127J37t2_leaf32 x ?_ hbounds ?_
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


end ProofLab.Erdos1011N41
