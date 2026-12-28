import ProofLab.Erdos1011N41S9A5L7R247J149T3Tree4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 420 ≤ 0
  · exact erdos1011_lp_n41_s9a5l7_R247J149t3_node38 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 420 := by omega
    exact erdos1011_lp_n41_s9a5l7_R247J149t3_node39 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
