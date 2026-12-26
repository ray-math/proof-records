import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Tree4

theorem erdos1011_lp_s10a6l5star_R255J229t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s10a6l5star_R255J229t2_node38 x hrows hbounds hidx

#print axioms erdos1011_lp_s10a6l5star_R255J229t2_infeasible
