import ProofLab.Erdos1011PriceS10A6L7EdgeGroup3_0

theorem erdos1011PriceS10A6L7Edge {R J : Nat}
    (hR : 0 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) :=
  erdos1011PriceS10A6L7EdgeGroup3_0 hR hJ hsub

#print axioms erdos1011PriceS10A6L7Edge
