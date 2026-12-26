import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Tree8

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_node72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 292 ≤ 0
  · exact erdos1011_lp_s8l5_R63J37t3_node70 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 292 := by omega
    exact erdos1011_lp_s8l5_R63J37t3_node71 x hrows hbounds hidx hr

