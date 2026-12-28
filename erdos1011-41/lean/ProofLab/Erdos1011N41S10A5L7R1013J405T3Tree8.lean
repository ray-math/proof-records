import ProofLab.Erdos1011N41S10A5L7R1013J405T3Tree6
import ProofLab.Erdos1011N41S10A5L7R1013J405T3Tree7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node64 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 436)
    (hpath1 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 516 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node60 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 516 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node63 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 436)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node51 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node64 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_node66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 436 ≤ 0
  · exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node50 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 436 := by omega
    exact erdos1011_lp_n41_s10a5l7_R1013J405t3_node65 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
