import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Leaves0
import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Tree8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 366)
    (hpath1 : 1 ≤ x 357)
    : False := by
  apply erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf0 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 366)
    : False := by
  by_cases hsplit : x 357 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node71 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 357 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node72 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_node74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 366 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node68 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 366 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R127J101t2_node73 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
