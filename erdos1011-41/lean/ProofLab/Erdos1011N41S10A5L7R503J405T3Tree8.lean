import ProofLab.Erdos1011N41S10A5L7R503J405T3Leaves0
import ProofLab.Erdos1011N41S10A5L7R503J405T3Tree7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node64 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 686)
    (hpath1 : 1 ≤ x 613)
    : False := by
  apply erdos1011_lp_n41_s10a5l7_R503J405t3_leaf0 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 686)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node63 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node64 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_node66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 686 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R503J405t3_node58 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 686 := by omega
    exact erdos1011_lp_n41_s10a5l7_R503J405t3_node65 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
