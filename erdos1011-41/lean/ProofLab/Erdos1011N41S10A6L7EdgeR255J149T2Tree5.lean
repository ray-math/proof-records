import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T2Tree4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 622 ≤ 0
  · exact erdos1011_lp_n41_s10a6l7edge_R255J149t2_node34 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 622 := by omega
    exact erdos1011_lp_n41_s10a6l7edge_R255J149t2_node39 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
