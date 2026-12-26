import ProofLab.Erdos1011SparseS10Pilot

theorem erdos1011_lp_s10a4l7_R247J149t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 73 21 0 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 73 21 0 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_sparse_s10a4l7_R247J149t2_pilot x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s10a4l7_R247J149t2_infeasible
