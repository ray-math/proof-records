import ProofLab.Erdos1011N41S8L5R239J101T2Tree1
import ProofLab.Erdos1011N41S8L5R239J101T2Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J101t2_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 172 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R239J101t2_node14 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 172 := by omega
    exact erdos1011_lp_n41_s8l5_R239J101t2_node31 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
