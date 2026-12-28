import ProofLab.Erdos1011N41S10A5L5R111J37T2Tree0
import ProofLab.Erdos1011N41S10A5L5R111J37T2Tree1
import ProofLab.Erdos1011N41S10A5L5R111J37T2Tree2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 684)
    (hpath2 : 1 ≤ x 686)
    (hpath3 : 1 ≤ x 694)
    (hpath4 : 1 ≤ x 806)
    (hpath5 : 1 ≤ x 812)
    (hpath6 : 1 ≤ x 814)
    (hpath7 : 1 ≤ x 822)
    : False := by
  by_cases hsplit : x 934 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R111J37t2_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 934 := by omega
    exact erdos1011_lp_n41_s10a5l5_R111J37t2_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 684)
    (hpath2 : 1 ≤ x 686)
    (hpath3 : 1 ≤ x 694)
    (hpath4 : 1 ≤ x 806)
    (hpath5 : 1 ≤ x 812)
    (hpath6 : 1 ≤ x 814)
    : False := by
  by_cases hsplit : x 822 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R111J37t2_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 822 := by omega
    exact erdos1011_lp_n41_s10a5l5_R111J37t2_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 684)
    (hpath2 : 1 ≤ x 686)
    (hpath3 : 1 ≤ x 694)
    (hpath4 : 1 ≤ x 806)
    (hpath5 : 1 ≤ x 812)
    : False := by
  by_cases hsplit : x 814 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R111J37t2_node8 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 814 := by omega
    exact erdos1011_lp_n41_s10a5l5_R111J37t2_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 684)
    (hpath2 : 1 ≤ x 686)
    (hpath3 : 1 ≤ x 694)
    (hpath4 : 1 ≤ x 806)
    : False := by
  by_cases hsplit : x 812 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R111J37t2_node7 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 812 := by omega
    exact erdos1011_lp_n41_s10a5l5_R111J37t2_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 684)
    (hpath2 : 1 ≤ x 686)
    (hpath3 : 1 ≤ x 694)
    : False := by
  by_cases hsplit : x 806 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R111J37t2_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 806 := by omega
    exact erdos1011_lp_n41_s10a5l5_R111J37t2_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 684)
    (hpath2 : 1 ≤ x 686)
    : False := by
  by_cases hsplit : x 694 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R111J37t2_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 694 := by omega
    exact erdos1011_lp_n41_s10a5l5_R111J37t2_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    (hpath1 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 686 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R111J37t2_node4 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 686 := by omega
    exact erdos1011_lp_n41_s10a5l5_R111J37t2_node29 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 678)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R111J37t2_node3 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_n41_s10a5l5_R111J37t2_node30 x hrows hbounds hidx hpath0 hr


end ProofLab.Erdos1011N41
