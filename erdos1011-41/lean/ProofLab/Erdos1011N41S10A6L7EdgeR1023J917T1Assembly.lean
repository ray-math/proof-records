import ProofLab.Erdos1011N41S10A6L7EdgeR1023J917T1Leaves0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R1023J917t1_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 1023 917 1, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 1023 917 1, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_s10a6l7edge_R1023J917t1_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_s10a6l7edge_R1023J917t1_infeasible

end ProofLab.Erdos1011N41
