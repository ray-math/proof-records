import ProofLab.Erdos1011PriceS10A4L9Group0_60

theorem erdos1011PriceS10A4L9Group1_10 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  exact erdos1011PriceS10A4L9Group0_60 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L9Group1_10
