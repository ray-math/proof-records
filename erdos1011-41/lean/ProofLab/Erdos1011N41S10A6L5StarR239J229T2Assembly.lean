import ProofLab.Erdos1011N41S10A6L5StarR239J229T2Tree4

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a6l5star_R239J229t2_node32 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a6l5star_R239J229t2_infeasible

end ProofLab.Erdos1011N41
