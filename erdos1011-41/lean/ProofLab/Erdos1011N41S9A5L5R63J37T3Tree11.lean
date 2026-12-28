import ProofLab.Erdos1011N41S9A5L5R63J37T3Tree0
import ProofLab.Erdos1011N41S9A5L5R63J37T3Tree10
import ProofLab.Erdos1011N41S9A5L5R63J37T3Tree8
import ProofLab.Erdos1011N41S9A5L5R63J37T3Tree9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : 1 ≤ x 357)
    (hpath3 : 1 ≤ x 360)
    : False := by
  by_cases hsplit : x 374 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node74 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 374 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node87 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : 1 ≤ x 357)
    : False := by
  by_cases hsplit : x 360 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node73 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 360 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node88 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    : False := by
  by_cases hsplit : x 357 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node64 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 357 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node89 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    : False := by
  by_cases hsplit : x 344 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node3 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 344 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node90 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 342 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node0 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 342 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node91 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
