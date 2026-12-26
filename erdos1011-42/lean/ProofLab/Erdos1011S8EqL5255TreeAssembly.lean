import ProofLab.Erdos1011S8EqL5255Tree17

theorem erdos1011S8EqL5255_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 255 101 1 30 2, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011S8EqL5255_node138 x hrows hbounds hidx

#print axioms erdos1011S8EqL5255_infeasible
