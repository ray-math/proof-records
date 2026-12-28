import ProofLab.Erdos1011N41S8L7R127J21T2Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 166 ≤ 0
  · exact erdos1011_lp_n41_s8l7_R127J21t2_node24 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 166 := by omega
    exact erdos1011_lp_n41_s8l7_R127J21t2_node31 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
