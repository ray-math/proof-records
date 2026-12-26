import ProofLab.Erdos1011SparseS9A6L5EdgeB2R127J101T3Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s9a6l5edge_R127J101t3_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s9a6l5edge_R127J101t3_infeasible
