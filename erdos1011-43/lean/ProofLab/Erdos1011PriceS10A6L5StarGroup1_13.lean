import ProofLab.Erdos1011PriceS10A6L5StarGroup0_78

theorem erdos1011PriceS10A6L5StarGroup1_13 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  exact erdos1011PriceS10A6L5StarGroup0_78 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L5StarGroup1_13
