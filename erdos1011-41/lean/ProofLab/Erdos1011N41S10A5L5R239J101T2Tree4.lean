import ProofLab.Erdos1011N41S10A5L5R239J101T2Tree0
import ProofLab.Erdos1011N41S10A5L5R239J101T2Tree1
import ProofLab.Erdos1011N41S10A5L5R239J101T2Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 1004)
    (hpath1 : 1 ≤ x 566)
    : False := by
  by_cases hsplit : x 580 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R239J101t2_node8 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 580 := by omega
    exact erdos1011_lp_n41_s10a5l5_R239J101t2_node31 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 1004)
    : False := by
  by_cases hsplit : x 566 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R239J101t2_node7 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 566 := by omega
    exact erdos1011_lp_n41_s10a5l5_R239J101t2_node32 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J101t2_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 1004 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R239J101t2_node6 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 1004 := by omega
    exact erdos1011_lp_n41_s10a5l5_R239J101t2_node33 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
