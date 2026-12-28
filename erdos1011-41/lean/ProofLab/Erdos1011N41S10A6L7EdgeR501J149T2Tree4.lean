import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T2Leaves0
import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T2Tree0
import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T2Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 748)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 645)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 748)
    (hpath3 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 645 ≤ 0
  · exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 645 := by omega
    exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 748)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node2 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    (hpath1 : 1 ≤ x 548)
    : False := by
  by_cases hsplit : x 748 ≤ 0
  · exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node1 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 748 := by omega
    exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node34 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 613 ≤ 0)
    : False := by
  by_cases hsplit : x 548 ≤ 0
  · exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node0 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 548 := by omega
    exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node35 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    : False := by
  apply erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node36 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a6l7edge_R501J149t2_node37 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
