import ProofLab.Erdos1011N41S9A5L5R127J101T3Tree13

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s9a5l5_R127J101t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s9a5l5_R127J101t3_node104 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s9a5l5_R127J101t3_infeasible

end ProofLab.Erdos1011N41
