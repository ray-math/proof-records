import ProofLab.Erdos1011N41S8L5R63J37T4Tree8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_node72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 292 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t4_node70 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 292 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t4_node71 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
