import ProofLab.Erdos1011SparseS10A5L5KeyR255J101T2R255J101T2Tree0
import ProofLab.Erdos1011SparseS10A5L5KeyR255J101T2R255J101T2Tree4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_s10a5l5_R255J101t2_node0 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_s10a5l5_R255J101t2_node39 x hrows hbounds hidx hr

