import ProofLab.Erdos1011N41S10A5L9R477J85T3Tree3
import ProofLab.Erdos1011N41S10A5L9R477J85T3Tree4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 424 ≤ 0
  · exact erdos1011_lp_n41_s10a5l9_R477J85t3_node28 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 424 := by omega
    exact erdos1011_lp_n41_s10a5l9_R477J85t3_node39 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
