import ProofLab.Erdos1011N41S9A5L5R63J37T4Tree0
import ProofLab.Erdos1011N41S9A5L5R63J37T4Tree1
import ProofLab.Erdos1011N41S9A5L5R63J37T4Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 421)
    (hpath1 : 1 ≤ x 424)
    : False := by
  by_cases hsplit : x 425 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t4_node12 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 425 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t4_node31 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 421)
    : False := by
  by_cases hsplit : x 424 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t4_node11 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 424 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t4_node32 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t4_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 421 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t4_node6 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 421 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t4_node33 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
