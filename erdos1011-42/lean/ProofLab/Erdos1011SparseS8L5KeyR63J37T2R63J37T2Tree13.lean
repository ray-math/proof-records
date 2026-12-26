import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Tree12
import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Tree8

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_node104 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 300 ≤ 0
  · exact erdos1011_lp_s8l5_R63J37t2_node64 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 300 := by omega
    exact erdos1011_lp_s8l5_R63J37t2_node103 x hrows hbounds hidx hr

