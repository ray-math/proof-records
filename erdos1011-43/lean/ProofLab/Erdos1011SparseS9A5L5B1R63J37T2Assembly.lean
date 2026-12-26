import ProofLab.Erdos1011SparseS9A5L5B1R63J37T2Tree4

theorem erdos1011_lp_s9a5l5_R63J37t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s9a5l5_R63J37t2_node38 x hrows hbounds hidx

#print axioms erdos1011_lp_s9a5l5_R63J37t2_infeasible
