import ProofLab.Erdos1011N41S10A5L5R127J101T5Tree0
import ProofLab.Erdos1011N41S10A5L5R127J101T5Tree16
import ProofLab.Erdos1011N41S10A5L5R127J101T5Tree20
import ProofLab.Erdos1011N41S10A5L5R127J101T5Tree5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_node168 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : 1 ≤ x 630)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t5_node128 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t5_node167 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_node169 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    : False := by
  by_cases hsplit : x 630 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t5_node47 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 630 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t5_node168 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_node170 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 596 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t5_node2 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 596 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t5_node169 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
