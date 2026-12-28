import ProofLab.Erdos1011N41S10A5L9R477J85T3Tree5

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s10a5l9_R477J85t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s10a5l9_R477J85t3_node40 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s10a5l9_R477J85t3_infeasible

end ProofLab.Erdos1011N41
