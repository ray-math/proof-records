import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T3R255J229T3Tree0
import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T3R255J229T3Tree3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 549 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J229t3_node0 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 549 := by omega
    exact erdos1011_lp_s10a5l5_R255J229t3_node31 x hrows hbounds hidx hr

