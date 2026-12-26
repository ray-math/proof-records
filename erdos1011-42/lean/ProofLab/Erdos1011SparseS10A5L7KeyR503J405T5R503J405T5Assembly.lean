import ProofLab.Erdos1011SparseS10A5L7KeyR503J405T5R503J405T5Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R503J405t5_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 503 405 5, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 503 405 5, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s10a5l7_R503J405t5_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s10a5l7_R503J405t5_infeasible
