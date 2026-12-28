import ProofLab.Erdos1011N41S8L7R127J21T2Tree4

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s8l7_R127J21t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s8l7_R127J21t2_node32 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s8l7_R127J21t2_infeasible

end ProofLab.Erdos1011N41
