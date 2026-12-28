import ProofLab.Erdos1011N41S10A5L7R247J149T5Tree1
import ProofLab.Erdos1011N41S10A5L7R247J149T5Tree4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 678 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R247J149t5_node8 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 678 := by omega
    exact erdos1011_lp_n41_s10a5l7_R247J149t5_node39 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
