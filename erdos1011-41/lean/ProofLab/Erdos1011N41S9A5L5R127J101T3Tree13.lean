import ProofLab.Erdos1011N41S9A5L5R127J101T3Tree12
import ProofLab.Erdos1011N41S9A5L5R127J101T3Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_node104 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 325 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R127J101t3_node28 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 325 := by omega
    exact erdos1011_lp_n41_s9a5l5_R127J101t3_node103 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
