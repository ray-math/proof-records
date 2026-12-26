import ProofLab.Erdos1011SparseS10A5L7KeyR127J21T3R127J21T3Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R127J21t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 3, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s10a5l7_R127J21t3_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s10a5l7_R127J21t3_infeasible
