import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Tree4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t2_node38 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t2_node39 x hrows hbounds hidx hr

