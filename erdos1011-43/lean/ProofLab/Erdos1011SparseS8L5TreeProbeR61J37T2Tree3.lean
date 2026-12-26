import ProofLab.Erdos1011SparseS8L5TreeProbeR61J37T2Tree2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 229)
    (hpath1 : 1 ≤ x 232)
    : False := by
  by_cases hsplit : x 260 ≤ 0
  · exact erdos1011_lp_s8l5_R61J37t2_node22 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 260 := by omega
    exact erdos1011_lp_s8l5_R61J37t2_node23 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 229)
    : False := by
  by_cases hsplit : x 232 ≤ 0
  · exact erdos1011_lp_s8l5_R61J37t2_node19 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 232 := by omega
    exact erdos1011_lp_s8l5_R61J37t2_node24 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 229 ≤ 0
  · exact erdos1011_lp_s8l5_R61J37t2_node16 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 229 := by omega
    exact erdos1011_lp_s8l5_R61J37t2_node25 x hrows hbounds hidx hr

