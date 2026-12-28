import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Tree31
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Tree9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_node256 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 648 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node76 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 648 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t5_node255 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
