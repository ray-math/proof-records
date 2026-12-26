import ProofLab.Erdos1011SparseS8L5KeyR63J37T4R63J37T4Tree4

theorem erdos1011_lp_s8l5_R63J37t4_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s8l5_R63J37t4_node38 x hrows hbounds hidx

#print axioms erdos1011_lp_s8l5_R63J37t4_infeasible
