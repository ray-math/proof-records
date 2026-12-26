import ProofLab.Erdos1011SparseS9A5L5B3R125J101T5Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R125J101t5_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 125 101 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 125 101 5, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s9a5l5_R125J101t5_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s9a5l5_R125J101t5_infeasible
