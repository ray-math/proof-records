import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T4Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t4_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 4, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s8l7_R119J21t4_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s8l7_R119J21t4_infeasible
