import ProofLab.Erdos1011PriceS10A5L9Range1022
import ProofLab.Erdos1011PriceS10A5L9Range1023

theorem erdos1011PriceS10A5L9Group0_61 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  by_cases h : R < 1023
  · exact erdos1011PriceS10A5L9Range1022 (by omega) hJ hsub
  ·
    exact erdos1011PriceS10A5L9Range1023 (by omega) hJ hsub

#print axioms erdos1011PriceS10A5L9Group0_61
