import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Leaves1
import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Tree2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 628 ≤ 0)
    (hpath1 : x 630 ≤ 0)
    (hpath2 : x 884 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 549)
    (hpath5 : 1 ≤ x 552)
    (hpath6 : 1 ≤ x 553)
    : False := by
  apply erdos1011_lp_s10a5l5_R255J229t2_leaf6 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a5l5_R255J229t2_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 628 ≤ 0)
    (hpath1 : x 630 ≤ 0)
    (hpath2 : x 884 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 549)
    (hpath5 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 553 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t2_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 553 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t2_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 628 ≤ 0)
    (hpath1 : x 630 ≤ 0)
    (hpath2 : x 884 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 549)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t2_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 628 ≤ 0)
    (hpath1 : x 630 ≤ 0)
    (hpath2 : x 884 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 549 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 549 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t2_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 628 ≤ 0)
    (hpath1 : x 630 ≤ 0)
    (hpath2 : x 884 ≤ 0)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t2_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t2_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 628 ≤ 0)
    (hpath1 : x 630 ≤ 0)
    (hpath2 : 1 ≤ x 884)
    : False := by
  apply erdos1011_lp_s10a5l5_R255J229t2_leaf5 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a5l5_R255J229t2_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 628 ≤ 0)
    (hpath1 : x 630 ≤ 0)
    : False := by
  by_cases hsplit : x 884 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t2_node28 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 884 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t2_node29 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 628 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 613 ≤ 0)
    (hpath3 : x 549 ≤ 0)
    : False := by
  apply erdos1011_lp_s10a5l5_R255J229t2_leaf4 x ?_ hbounds ?_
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

