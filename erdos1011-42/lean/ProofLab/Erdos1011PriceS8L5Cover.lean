import ProofLab.Erdos1011PriceS8L5Group2_0

theorem erdos1011PriceS8L5 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) :=
  erdos1011PriceS8L5Group2_0 hR hJ hsub

#print axioms erdos1011PriceS8L5
