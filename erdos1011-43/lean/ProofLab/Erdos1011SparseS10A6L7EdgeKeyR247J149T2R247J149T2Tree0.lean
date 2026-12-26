import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T2R247J149T2Leaves3
import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T2R247J149T2Leaves4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_node0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 568 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 616 ≤ 0)
    : False := by
  apply erdos1011_lp_s10a6l7edge_R247J149t2_leaf16 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a6l7edge_R247J149t2_node1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 568 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 616)
    : False := by
  apply erdos1011_lp_s10a6l7edge_R247J149t2_leaf15 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a6l7edge_R247J149t2_node2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 568 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_s10a6l7edge_R247J149t2_node0 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_s10a6l7edge_R247J149t2_node1 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_node3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 568 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    : False := by
  apply erdos1011_lp_s10a6l7edge_R247J149t2_leaf14 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a6l7edge_R247J149t2_node4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 568 ≤ 0)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_s10a6l7edge_R247J149t2_node2 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_s10a6l7edge_R247J149t2_node3 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_node5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 568)
    (hpath1 : x 648 ≤ 0)
    (hpath2 : x 613 ≤ 0)
    (hpath3 : x 628 ≤ 0)
    : False := by
  apply erdos1011_lp_s10a6l7edge_R247J149t2_leaf13 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a6l7edge_R247J149t2_node6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 568)
    (hpath1 : x 648 ≤ 0)
    (hpath2 : x 613 ≤ 0)
    (hpath3 : 1 ≤ x 628)
    : False := by
  apply erdos1011_lp_s10a6l7edge_R247J149t2_leaf12 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a6l7edge_R247J149t2_node7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 568)
    (hpath1 : x 648 ≤ 0)
    (hpath2 : x 613 ≤ 0)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_s10a6l7edge_R247J149t2_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_s10a6l7edge_R247J149t2_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

