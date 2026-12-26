import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Tree4

theorem erdos1011_lp_s10a7l5edge_R255J229t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s10a7l5edge_R255J229t2_node38 x hrows hbounds hidx

#print axioms erdos1011_lp_s10a7l5edge_R255J229t2_infeasible
