import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Tree0
import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Tree2
import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Tree8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_node72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 841)
    (hpath1 : 1 ≤ x 969)
    (hpath2 : 1 ≤ x 1033)
    (hpath3 : 1 ≤ x 3)
    (hpath4 : 1 ≤ x 6)
    (hpath5 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node66 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node71 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_node73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 841)
    (hpath1 : 1 ≤ x 969)
    (hpath2 : 1 ≤ x 1033)
    (hpath3 : 1 ≤ x 3)
    (hpath4 : 1 ≤ x 6)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node65 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node72 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_node74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 841)
    (hpath1 : 1 ≤ x 969)
    (hpath2 : 1 ≤ x 1033)
    (hpath3 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 6 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node64 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 6 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node73 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_node75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 841)
    (hpath1 : 1 ≤ x 969)
    (hpath2 : 1 ≤ x 1033)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node74 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_node76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 841)
    (hpath1 : 1 ≤ x 969)
    : False := by
  by_cases hsplit : x 1033 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node2 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 1033 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node75 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_node77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 841)
    : False := by
  by_cases hsplit : x 969 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node1 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 969 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node76 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_node78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 841 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node0 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 841 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R63J37t2_node77 x hrows hbounds hidx hr


end ProofLab.Erdos1011N41
