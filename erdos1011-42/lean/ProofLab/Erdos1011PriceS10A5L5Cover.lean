import ProofLab.Erdos1011PriceS10A5L5Group3_0

theorem erdos1011PriceS10A5L5 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) :=
  erdos1011PriceS10A5L5Group3_0 hR hJ hsub

#print axioms erdos1011PriceS10A5L5
