import ProofLab.Erdos1011PriceN41S10A5L7Group1_6
import ProofLab.Erdos1011PriceN41S10A5L7Group1_7
import ProofLab.Erdos1011PriceN41S10A5L7Group1_8
import ProofLab.Erdos1011PriceN41S10A5L7Group1_9
import ProofLab.Erdos1011PriceN41S10A5L7Group1_10
import ProofLab.Erdos1011PriceN41S10A5L7Group1_11

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group2_1 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 767
  · exact erdos1011PriceN41S10A5L7Group1_6 (by omega) hJ hsub
  ·
    by_cases h : R < 851
    · exact erdos1011PriceN41S10A5L7Group1_7 (by omega) hJ hsub
    ·
      by_cases h : R < 895
      · exact erdos1011PriceN41S10A5L7Group1_8 (by omega) hJ hsub
      ·
        by_cases h : R < 947
        · exact erdos1011PriceN41S10A5L7Group1_9 (by omega) hJ hsub
        ·
          by_cases h : R < 988
          · exact erdos1011PriceN41S10A5L7Group1_10 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Group1_11 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group2_1

end ProofLab.Erdos1011N41
