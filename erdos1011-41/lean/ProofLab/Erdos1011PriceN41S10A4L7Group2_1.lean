import ProofLab.Erdos1011PriceN41S10A4L7Group1_6
import ProofLab.Erdos1011PriceN41S10A4L7Group1_7
import ProofLab.Erdos1011PriceN41S10A4L7Group1_8
import ProofLab.Erdos1011PriceN41S10A4L7Group1_9
import ProofLab.Erdos1011PriceN41S10A4L7Group1_10
import ProofLab.Erdos1011PriceN41S10A4L7Group1_11

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group2_1 {R J : Nat}
    (hR : 726 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 776
  · exact erdos1011PriceN41S10A4L7Group1_6 (by omega) hJ hsub
  ·
    by_cases h : R < 855
    · exact erdos1011PriceN41S10A4L7Group1_7 (by omega) hJ hsub
    ·
      by_cases h : R < 903
      · exact erdos1011PriceN41S10A4L7Group1_8 (by omega) hJ hsub
      ·
        by_cases h : R < 950
        · exact erdos1011PriceN41S10A4L7Group1_9 (by omega) hJ hsub
        ·
          by_cases h : R < 991
          · exact erdos1011PriceN41S10A4L7Group1_10 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group1_11 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group2_1

end ProofLab.Erdos1011N41
