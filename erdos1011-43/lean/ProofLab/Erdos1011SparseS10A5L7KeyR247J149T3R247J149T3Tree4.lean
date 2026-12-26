import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T3R247J149T3Leaves0
import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T3R247J149T3Tree1
import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T3R247J149T3Tree3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    (hpath2 : 1 ≤ x 676)
    : False := by
  apply erdos1011_lp_s10a5l7_R247J149t3_leaf1 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a5l7_R247J149t3_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : x 646 ≤ 0)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_s10a5l7_R247J149t3_node31 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_s10a5l7_R247J149t3_node32 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 646)
    : False := by
  apply erdos1011_lp_s10a5l7_R247J149t3_leaf0 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a5l7_R247J149t3_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    : False := by
  by_cases hsplit : x 646 ≤ 0
  · exact erdos1011_lp_s10a5l7_R247J149t3_node33 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 646 := by omega
    exact erdos1011_lp_s10a5l7_R247J149t3_node34 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 678 ≤ 0
  · exact erdos1011_lp_s10a5l7_R247J149t3_node8 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 678 := by omega
    exact erdos1011_lp_s10a5l7_R247J149t3_node35 x hrows hbounds hidx hr

