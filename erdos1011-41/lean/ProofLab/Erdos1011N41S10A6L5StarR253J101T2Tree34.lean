import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Tree15
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Tree33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node272 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 632 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node126 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 632 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node271 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
