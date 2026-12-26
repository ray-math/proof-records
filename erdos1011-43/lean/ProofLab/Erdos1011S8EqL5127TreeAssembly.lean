import ProofLab.Erdos1011S8EqL5127Tree17

theorem erdos1011S8EqL5127_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (6 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 127 101 2 34 6, ∀ p ∈ r.coeffs, p.1 < 4096) : False :=
  erdos1011S8EqL5127_node140 x hrows hbounds hidx

#print axioms erdos1011S8EqL5127_infeasible
