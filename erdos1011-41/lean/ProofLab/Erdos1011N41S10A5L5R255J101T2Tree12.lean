import ProofLab.Erdos1011N41S10A5L5R255J101T2Tree11
import ProofLab.Erdos1011N41S10A5L5R255J101T2Tree9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 998 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t2_node78 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 998 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t2_node95 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
