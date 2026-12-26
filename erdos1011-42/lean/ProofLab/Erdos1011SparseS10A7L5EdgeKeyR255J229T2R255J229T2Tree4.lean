import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Leaves0
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Tree2
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Tree3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 886)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 617 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 617 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 886)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 616)
    : False := by
  apply erdos1011_lp_s10a7l5edge_R255J229t2_leaf0 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 886)
    (hpath3 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 886)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : 1 ≤ x 652)
    : False := by
  by_cases hsplit : x 886 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node26 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 886 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node35 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node25 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node36 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 630 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node20 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 630 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node37 x hrows hbounds hidx hr

