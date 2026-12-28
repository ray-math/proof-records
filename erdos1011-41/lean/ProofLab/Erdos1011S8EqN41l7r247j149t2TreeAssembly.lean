import ProofLab.Erdos1011S8EqN41l7r247j149t2Tree12

namespace ProofLab.Erdos1011N41

theorem erdos1011S8EqN41l7r247j149t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011S8EqN41l7r247j149t2_node48 x hrows hbounds hidx

#print axioms erdos1011S8EqN41l7r247j149t2_infeasible

end ProofLab.Erdos1011N41
