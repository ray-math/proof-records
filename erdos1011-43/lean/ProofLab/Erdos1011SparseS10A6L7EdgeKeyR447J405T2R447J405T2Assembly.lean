import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR447J405T2R447J405T2Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R447J405t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 447 405 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 447 405 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s10a6l7edge_R447J405t2_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s10a6l7edge_R447J405t2_infeasible
