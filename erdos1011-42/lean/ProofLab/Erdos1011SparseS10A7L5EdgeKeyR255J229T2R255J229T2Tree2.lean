import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Leaves1
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Leaves2
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Tree1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 620 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 620 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    : False := by
  apply erdos1011_lp_s10a7l5edge_R255J229t2_leaf10 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 620 ≤ 0)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node16 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node17 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 620)
    : False := by
  apply erdos1011_lp_s10a7l5edge_R255J229t2_leaf9 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    : False := by
  by_cases hsplit : x 620 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node18 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 620 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node19 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    : False := by
  apply erdos1011_lp_s10a7l5edge_R255J229t2_leaf8 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    (hpath3 : 1 ≤ x 628)
    : False := by
  apply erdos1011_lp_s10a7l5edge_R255J229t2_leaf7 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a7l5edge_R255J229t2_node23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_s10a7l5edge_R255J229t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_s10a7l5edge_R255J229t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

