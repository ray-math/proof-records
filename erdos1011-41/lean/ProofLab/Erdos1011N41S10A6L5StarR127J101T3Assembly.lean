import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Tree154

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a6l5star_R127J101t3_node1236 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a6l5star_R127J101t3_infeasible

end ProofLab.Erdos1011N41
