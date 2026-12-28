import ProofLab.Erdos1011S8EqN41l7r255j149t1Tree19

namespace ProofLab.Erdos1011N41

theorem erdos1011S8EqN41l7r255j149t1_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011S8EqN41l7r255j149t1_node76 x hrows hbounds hidx

#print axioms erdos1011S8EqN41l7r255j149t1_infeasible

end ProofLab.Erdos1011N41
