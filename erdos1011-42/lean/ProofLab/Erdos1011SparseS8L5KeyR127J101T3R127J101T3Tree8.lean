import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Leaves0
import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Tree2
import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Tree5
import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Tree6
import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Tree7

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_node64 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : 1 ≤ x 229)
    : False := by
  by_cases hsplit : x 232 ≤ 0
  · exact erdos1011_lp_s8l5_R127J101t3_node54 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 232 := by omega
    exact erdos1011_lp_s8l5_R127J101t3_node63 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_node65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : x 230 ≤ 0)
    : False := by
  by_cases hsplit : x 229 ≤ 0
  · exact erdos1011_lp_s8l5_R127J101t3_node47 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 229 := by omega
    exact erdos1011_lp_s8l5_R127J101t3_node64 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_node66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    (hpath1 : 1 ≤ x 230)
    : False := by
  apply erdos1011_lp_s8l5_R127J101t3_leaf0 x ?_ hbounds ?_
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
theorem erdos1011_lp_s8l5_R127J101t3_node67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 212)
    : False := by
  by_cases hsplit : x 230 ≤ 0
  · exact erdos1011_lp_s8l5_R127J101t3_node65 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 230 := by omega
    exact erdos1011_lp_s8l5_R127J101t3_node66 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_node68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 212 ≤ 0
  · exact erdos1011_lp_s8l5_R127J101t3_node20 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 212 := by omega
    exact erdos1011_lp_s8l5_R127J101t3_node67 x hrows hbounds hidx hr

