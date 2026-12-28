import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T3Tree4

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s9a6l5edge_R127J101t3_node32 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s9a6l5edge_R127J101t3_infeasible

end ProofLab.Erdos1011N41
