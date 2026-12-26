import ProofLab.Erdos1011PriceS9A4L9Group2_0

theorem erdos1011PriceS9A4L9 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) :=
  erdos1011PriceS9A4L9Group2_0 hR hJ hsub

#print axioms erdos1011PriceS9A4L9
