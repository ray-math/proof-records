import ProofLab.Erdos1011S8EqL7247Tree1

theorem erdos1011S8EqL7247_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011S8EqL7247_node12 x hrows hbounds hidx

#print axioms erdos1011S8EqL7247_infeasible
