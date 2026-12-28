import ProofLab.Erdos1011S8EqN41l5r255j101t1Tree115

namespace ProofLab.Erdos1011N41

theorem erdos1011S8EqN41l5r255j101t1_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011S8EqN41l5r255j101t1_node462 x hrows hbounds hidx

#print axioms erdos1011S8EqN41l5r255j101t1_infeasible

end ProofLab.Erdos1011N41
