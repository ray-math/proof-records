import ProofLab.Erdos1011PriceN41S10A4L7Group0_66
import ProofLab.Erdos1011PriceN41S10A4L7Group0_67
import ProofLab.Erdos1011PriceN41S10A4L7Group0_68
import ProofLab.Erdos1011PriceN41S10A4L7Group0_69
import ProofLab.Erdos1011PriceN41S10A4L7Group0_70
import ProofLab.Erdos1011PriceN41S10A4L7Group0_71

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group1_11 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 998
  · exact erdos1011PriceN41S10A4L7Group0_66 (by omega) hJ hsub
  ·
    by_cases h : R < 1004
    · exact erdos1011PriceN41S10A4L7Group0_67 (by omega) hJ hsub
    ·
      by_cases h : R < 1010
      · exact erdos1011PriceN41S10A4L7Group0_68 (by omega) hJ hsub
      ·
        by_cases h : R < 1016
        · exact erdos1011PriceN41S10A4L7Group0_69 (by omega) hJ hsub
        ·
          by_cases h : R < 1022
          · exact erdos1011PriceN41S10A4L7Group0_70 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group0_71 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group1_11

end ProofLab.Erdos1011N41
