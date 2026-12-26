import ProofLab.Erdos1011SparseS9A5L5B1R63J37T2Tree0
import ProofLab.Erdos1011SparseS9A5L5B1R63J37T2Tree1
import ProofLab.Erdos1011SparseS9A5L5B1R63J37T2Tree2
import ProofLab.Erdos1011SparseS9A5L5B1R63J37T2Tree3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 421)
    (hpath1 : 1 ≤ x 485)
    (hpath2 : 1 ≤ x 424)
    (hpath3 : 1 ≤ x 425)
    (hpath4 : 1 ≤ x 440)
    (hpath5 : 1 ≤ x 452)
    : False := by
  by_cases hsplit : x 453 ≤ 0
  · exact erdos1011_lp_s9a5l5_R63J37t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 453 := by omega
    exact erdos1011_lp_s9a5l5_R63J37t2_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 421)
    (hpath1 : 1 ≤ x 485)
    (hpath2 : 1 ≤ x 424)
    (hpath3 : 1 ≤ x 425)
    (hpath4 : 1 ≤ x 440)
    : False := by
  by_cases hsplit : x 452 ≤ 0
  · exact erdos1011_lp_s9a5l5_R63J37t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 452 := by omega
    exact erdos1011_lp_s9a5l5_R63J37t2_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 421)
    (hpath1 : 1 ≤ x 485)
    (hpath2 : 1 ≤ x 424)
    (hpath3 : 1 ≤ x 425)
    : False := by
  by_cases hsplit : x 440 ≤ 0
  · exact erdos1011_lp_s9a5l5_R63J37t2_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 440 := by omega
    exact erdos1011_lp_s9a5l5_R63J37t2_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 421)
    (hpath1 : 1 ≤ x 485)
    (hpath2 : 1 ≤ x 424)
    : False := by
  by_cases hsplit : x 425 ≤ 0
  · exact erdos1011_lp_s9a5l5_R63J37t2_node17 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 425 := by omega
    exact erdos1011_lp_s9a5l5_R63J37t2_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 421)
    (hpath1 : 1 ≤ x 485)
    : False := by
  by_cases hsplit : x 424 ≤ 0
  · exact erdos1011_lp_s9a5l5_R63J37t2_node16 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 424 := by omega
    exact erdos1011_lp_s9a5l5_R63J37t2_node35 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 421)
    : False := by
  by_cases hsplit : x 485 ≤ 0
  · exact erdos1011_lp_s9a5l5_R63J37t2_node11 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 485 := by omega
    exact erdos1011_lp_s9a5l5_R63J37t2_node36 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 421 ≤ 0
  · exact erdos1011_lp_s9a5l5_R63J37t2_node6 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 421 := by omega
    exact erdos1011_lp_s9a5l5_R63J37t2_node37 x hrows hbounds hidx hr

