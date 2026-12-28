import ProofLab.Erdos1011N41S10A5L7R501J149T4Tree0
import ProofLab.Erdos1011N41S10A5L7R501J149T4Tree1
import ProofLab.Erdos1011N41S10A5L7R501J149T4Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 680)
    (hpath2 : 1 ≤ x 696)
    (hpath3 : 1 ≤ x 772)
    : False := by
  by_cases hsplit : x 776 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t4_node8 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 776 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t4_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 680)
    (hpath2 : 1 ≤ x 696)
    : False := by
  by_cases hsplit : x 772 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t4_node7 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 772 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t4_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 680)
    : False := by
  by_cases hsplit : x 696 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t4_node6 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 696 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t4_node33 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    : False := by
  by_cases hsplit : x 680 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t4_node5 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 680 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t4_node34 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 648 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R501J149t4_node0 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 648 := by omega
    exact erdos1011_lp_n41_s10a5l7_R501J149t4_node35 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
