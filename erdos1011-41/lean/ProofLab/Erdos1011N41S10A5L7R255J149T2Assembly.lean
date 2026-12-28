import ProofLab.Erdos1011N41S10A5L7R255J149T2Tree13

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a5l7_R255J149t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a5l7_R255J149t2_node110 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a5l7_R255J149t2_infeasible

end ProofLab.Erdos1011N41
