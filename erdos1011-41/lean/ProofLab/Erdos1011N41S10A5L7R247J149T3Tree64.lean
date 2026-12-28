import ProofLab.Erdos1011N41S10A5L7R247J149T3Tree32
import ProofLab.Erdos1011N41S10A5L7R247J149T3Tree62
import ProofLab.Erdos1011N41S10A5L7R247J149T3Tree63

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node512 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 646)
    : False := by
  by_cases hsplit : x 686 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node498 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 686 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node511 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node513 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    : False := by
  by_cases hsplit : x 646 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node497 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 646 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node512 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_node514 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 678 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t3_node260 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 678 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t3_node513 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
