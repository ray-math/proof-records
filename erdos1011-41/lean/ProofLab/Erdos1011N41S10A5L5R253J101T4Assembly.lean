import ProofLab.Erdos1011N41S10A5L5R253J101T4Tree19

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a5l5_R253J101t4_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a5l5_R253J101t4_node156 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a5l5_R253J101t4_infeasible

end ProofLab.Erdos1011N41
