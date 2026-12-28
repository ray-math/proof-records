import ProofLab.Erdos1011N41S10A5L5R253J101T2Tree35
import ProofLab.Erdos1011N41S10A5L5R253J101T2Tree37

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_node304 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 870 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R253J101t2_node282 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 870 := by omega
    exact erdos1011_lp_n41_s10a5l5_R253J101t2_node303 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
