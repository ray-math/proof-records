import ProofLab.Erdos1011PriceS10A7L5EdgeGroup0_78

theorem erdos1011PriceS10A7L5EdgeGroup1_13 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  exact erdos1011PriceS10A7L5EdgeGroup0_78 (by omega) hJ hsub

#print axioms erdos1011PriceS10A7L5EdgeGroup1_13
