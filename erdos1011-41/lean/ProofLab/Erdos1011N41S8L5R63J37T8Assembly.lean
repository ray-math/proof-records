import ProofLab.Erdos1011N41S8L5R63J37T8Leaves0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t8_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 8, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 8, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_n41_s8l5_R63J37t8_leaf0 x ?_ hbounds ?_
  · simpa only [List.append_nil] using hrows
  · simpa only [List.append_nil] using hidx

#print axioms erdos1011_lp_n41_s8l5_R63J37t8_infeasible

end ProofLab.Erdos1011N41
