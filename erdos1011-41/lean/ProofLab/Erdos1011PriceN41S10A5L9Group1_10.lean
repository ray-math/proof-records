import ProofLab.Erdos1011PriceN41S10A5L9Group0_60
import ProofLab.Erdos1011PriceN41S10A5L9Group0_61

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group1_10 {R J : Nat}
    (hR : 1016 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 1022
  · exact erdos1011PriceN41S10A5L9Group0_60 (by omega) hJ hsub
  ·
    exact erdos1011PriceN41S10A5L9Group0_61 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group1_10

end ProofLab.Erdos1011N41
