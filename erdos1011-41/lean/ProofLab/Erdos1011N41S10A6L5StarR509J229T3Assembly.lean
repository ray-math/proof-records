import ProofLab.Erdos1011N41S10A6L5StarR509J229T3Tree12

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a6l5star_R509J229t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a6l5star_R509J229t3_node100 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a6l5star_R509J229t3_infeasible

end ProofLab.Erdos1011N41
