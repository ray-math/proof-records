import ProofLab.Erdos1011N41S10A5L5R509J229T3Tree14

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a5l5_R509J229t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a5l5_R509J229t3_node112 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a5l5_R509J229t3_infeasible

end ProofLab.Erdos1011N41
