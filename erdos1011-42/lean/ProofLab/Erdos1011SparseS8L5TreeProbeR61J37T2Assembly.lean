import ProofLab.Erdos1011SparseS8L5TreeProbeR61J37T2Tree3

theorem erdos1011_lp_s8l5_R61J37t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s8l5_R61J37t2_node26 x hrows hbounds hidx

#print axioms erdos1011_lp_s8l5_R61J37t2_infeasible
