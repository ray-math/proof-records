import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Tree12

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a6l7edge_R503J405t3_node98 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a6l7edge_R503J405t3_infeasible

end ProofLab.Erdos1011N41
