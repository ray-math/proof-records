import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Tree2
import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Tree37
import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Tree45

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node368 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 8 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node360 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 8 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node367 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node369 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node303 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node368 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node370 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 600 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node22 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 600 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node369 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
