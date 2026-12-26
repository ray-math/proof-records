import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T2R247J149T2Tree4

theorem erdos1011_lp_s10a6l7edge_R247J149t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s10a6l7edge_R247J149t2_node32 x hrows hbounds hidx

#print axioms erdos1011_lp_s10a6l7edge_R247J149t2_infeasible
