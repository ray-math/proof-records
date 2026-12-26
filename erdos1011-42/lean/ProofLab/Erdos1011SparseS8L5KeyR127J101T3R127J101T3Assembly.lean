import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Tree8

theorem erdos1011_lp_s8l5_R127J101t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s8l5_R127J101t3_node68 x hrows hbounds hidx

#print axioms erdos1011_lp_s8l5_R127J101t3_infeasible
