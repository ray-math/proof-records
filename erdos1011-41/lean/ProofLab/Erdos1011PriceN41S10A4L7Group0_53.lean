import ProofLab.Erdos1011PriceN41S10A4L7Range892
import ProofLab.Erdos1011PriceN41S10A4L7Range893
import ProofLab.Erdos1011PriceN41S10A4L7Range894
import ProofLab.Erdos1011PriceN41S10A4L7Range895
import ProofLab.Erdos1011PriceN41S10A4L7Range896
import ProofLab.Erdos1011PriceN41S10A4L7Range901

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_53 {R J : Nat}
    (hR : 892 ≤ R ∧ R < 903) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 893
  · exact erdos1011PriceN41S10A4L7Range892 (by omega) hJ hsub
  ·
    by_cases h : R < 894
    · exact erdos1011PriceN41S10A4L7Range893 (by omega) hJ hsub
    ·
      by_cases h : R < 895
      · exact erdos1011PriceN41S10A4L7Range894 (by omega) hJ hsub
      ·
        by_cases h : R < 896
        · exact erdos1011PriceN41S10A4L7Range895 (by omega) hJ hsub
        ·
          by_cases h : R < 901
          · exact erdos1011PriceN41S10A4L7Range896 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range901 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_53

end ProofLab.Erdos1011N41
