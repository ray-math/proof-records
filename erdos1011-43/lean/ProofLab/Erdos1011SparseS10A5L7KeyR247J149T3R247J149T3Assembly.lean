import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T3R247J149T3Tree4

theorem erdos1011_lp_s10a5l7_R247J149t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_s10a5l7_R247J149t3_node36 x hrows hbounds hidx

#print axioms erdos1011_lp_s10a5l7_R247J149t3_infeasible
