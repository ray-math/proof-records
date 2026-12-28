import ProofLab.Erdos1011S8EqN41l5r127j101t2Tree96

namespace ProofLab.Erdos1011N41

theorem erdos1011S8EqN41l5r127j101t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011S8EqN41l5r127j101t2_node384 x hrows hbounds hidx

#print axioms erdos1011S8EqN41l5r127j101t2_infeasible

end ProofLab.Erdos1011N41
