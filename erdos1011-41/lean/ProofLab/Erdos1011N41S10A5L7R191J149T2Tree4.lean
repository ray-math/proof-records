import ProofLab.Erdos1011N41S10A5L7R191J149T2Tree0
import ProofLab.Erdos1011N41S10A5L7R191J149T2Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 552)
    (hpath1 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R191J149t2_node6 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_s10a5l7_R191J149t2_node31 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R191J149t2_node5 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_s10a5l7_R191J149t2_node32 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R191J149t2_node2 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_n41_s10a5l7_R191J149t2_node33 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
