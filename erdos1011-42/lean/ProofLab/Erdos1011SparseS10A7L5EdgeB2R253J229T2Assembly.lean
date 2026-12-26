import ProofLab.Erdos1011SparseS10A7L5EdgeB2R253J229T2Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R253J229t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 253 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 253 229 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s10a7l5edge_R253J229t2_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s10a7l5edge_R253J229t2_infeasible
