import ProofLab.Erdos1011PriceS9A4L9Range511

theorem erdos1011PriceS9A4L9Group0_19 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  exact erdos1011PriceS9A4L9Range511 (by omega) hJ hsub

#print axioms erdos1011PriceS9A4L9Group0_19
