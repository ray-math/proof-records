import ProofLab.Erdos1011PriceN41S10A5L9Group1_6
import ProofLab.Erdos1011PriceN41S10A5L9Group1_7
import ProofLab.Erdos1011PriceN41S10A5L9Group1_8
import ProofLab.Erdos1011PriceN41S10A5L9Group1_9
import ProofLab.Erdos1011PriceN41S10A5L9Group1_10

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group2_1 {R J : Nat}
    (hR : 777 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 861
  · exact erdos1011PriceN41S10A5L9Group1_6 (by omega) hJ hsub
  ·
    by_cases h : R < 921
    · exact erdos1011PriceN41S10A5L9Group1_7 (by omega) hJ hsub
    ·
      by_cases h : R < 974
      · exact erdos1011PriceN41S10A5L9Group1_8 (by omega) hJ hsub
      ·
        by_cases h : R < 1016
        · exact erdos1011PriceN41S10A5L9Group1_9 (by omega) hJ hsub
        ·
          exact erdos1011PriceN41S10A5L9Group1_10 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group2_1

end ProofLab.Erdos1011N41
