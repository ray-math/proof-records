import ProofLab.Erdos1011LPV2S8L7PilotR55J21T2Leaves0

/- Conditional pilot assembly; Lean test pending. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R55J21t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 55 21 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 55 21 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s8l7_R55J21t2_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s8l7_R55J21t2_infeasible
