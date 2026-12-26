import ProofLab.Erdos1011SparseS10A6L5StarKeyR1023J485T1R1023J485T1Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R1023J485t1_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 1023 485 1, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 1023 485 1, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_s10a6l5star_R1023J485t1_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_s10a6l5star_R1023J485t1_infeasible
