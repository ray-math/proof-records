import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Tree24

theorem erdos1011_lp_s10a6l5star_R127J101t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s10a6l5star_R127J101t3_node198 x hrows hbounds hidx

#print axioms erdos1011_lp_s10a6l5star_R127J101t3_infeasible
