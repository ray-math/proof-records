import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Tree0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Tree10

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_node88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 596 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t4_node0 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 596 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t4_node87 x hrows hbounds hidx hr

