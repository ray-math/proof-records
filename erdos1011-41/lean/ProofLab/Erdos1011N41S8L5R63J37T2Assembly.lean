import ProofLab.Erdos1011N41S8L5R63J37T2Tree22

namespace ProofLab.Erdos1011N41

theorem erdos1011_lp_n41_s8l5_R63J37t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011_lp_n41_s8l5_R63J37t2_node182 x hrows hbounds hidx

#print axioms erdos1011_lp_n41_s8l5_R63J37t2_infeasible

end ProofLab.Erdos1011N41
