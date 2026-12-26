import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Leaves78
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Leaves79
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Leaves80
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Tree3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : x 614 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : 1 ≤ x 750)
    (hpath6 : 1 ≤ x 630)
    : False := by
  by_cases hsplit : x 620 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t2_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 620 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t2_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : x 614 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    (hpath4 : x 628 ≤ 0)
    (hpath5 : 1 ≤ x 750)
    : False := by
  by_cases hsplit : x 630 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t2_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 630 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t2_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : x 614 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    (hpath4 : x 628 ≤ 0)
    : False := by
  by_cases hsplit : x 750 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t2_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 750 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t2_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : x 614 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : x 878 ≤ 0)
    (hpath6 : x 644 ≤ 0)
    (hpath7 : x 646 ≤ 0)
    : False := by
  apply erdos1011_lp_s10a5l5_R127J101t2_leaf80 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a5l5_R127J101t2_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : x 614 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : x 878 ≤ 0)
    (hpath6 : x 644 ≤ 0)
    (hpath7 : 1 ≤ x 646)
    : False := by
  apply erdos1011_lp_s10a5l5_R127J101t2_leaf79 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a5l5_R127J101t2_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : x 614 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : x 878 ≤ 0)
    (hpath6 : x 644 ≤ 0)
    : False := by
  by_cases hsplit : x 646 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t2_node35 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 646 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t2_node36 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : x 614 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : x 878 ≤ 0)
    (hpath6 : 1 ≤ x 644)
    : False := by
  apply erdos1011_lp_s10a5l5_R127J101t2_leaf78 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a5l5_R127J101t2_node39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : x 614 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : x 878 ≤ 0)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t2_node37 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t2_node38 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

