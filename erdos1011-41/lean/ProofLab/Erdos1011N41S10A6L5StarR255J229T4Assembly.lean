import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Tree24

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a6l5star_R255J229t4_node196 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a6l5star_R255J229t4_infeasible

end ProofLab.Erdos1011N41
