import ProofLab.Erdos1011PriceS9A4L7Group0_24

theorem erdos1011PriceS9A4L7Group1_4 {R J : Nat}
    (hR : 508 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  exact erdos1011PriceS9A4L7Group0_24 (by omega) hJ hsub

#print axioms erdos1011PriceS9A4L7Group1_4
