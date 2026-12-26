import ProofLab.Erdos1011PriceS10A5L7Group2_0
import ProofLab.Erdos1011PriceS10A5L7Group2_1

theorem erdos1011PriceS10A5L7Group3_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  by_cases h : R < 723
  · exact erdos1011PriceS10A5L7Group2_0 (by omega) hJ hsub
  ·
    exact erdos1011PriceS10A5L7Group2_1 (by omega) hJ hsub

#print axioms erdos1011PriceS10A5L7Group3_0
