import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Tree16
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Tree19
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Tree3
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Tree30

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_node248 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 653)
    (hpath1 : 1 ≤ x 744)
    : False := by
  by_cases hsplit : x 664 ≤ 0
  · exact erdos1011_lp_n41_s10a7l5edge_R127J101t2_node152 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 664 := by omega
    exact erdos1011_lp_n41_s10a7l5edge_R127J101t2_node247 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_node249 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 653)
    : False := by
  by_cases hsplit : x 744 ≤ 0
  · exact erdos1011_lp_n41_s10a7l5edge_R127J101t2_node131 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 744 := by omega
    exact erdos1011_lp_n41_s10a7l5edge_R127J101t2_node248 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_node250 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 653 ≤ 0
  · exact erdos1011_lp_n41_s10a7l5edge_R127J101t2_node24 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 653 := by omega
    exact erdos1011_lp_n41_s10a7l5edge_R127J101t2_node249 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
