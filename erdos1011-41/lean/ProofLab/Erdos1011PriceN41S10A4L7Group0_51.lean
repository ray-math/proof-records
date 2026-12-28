import ProofLab.Erdos1011PriceN41S10A4L7Range879
import ProofLab.Erdos1011PriceN41S10A4L7Range880
import ProofLab.Erdos1011PriceN41S10A4L7Range882
import ProofLab.Erdos1011PriceN41S10A4L7Range883
import ProofLab.Erdos1011PriceN41S10A4L7Range884
import ProofLab.Erdos1011PriceN41S10A4L7Range885

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_51 {R J : Nat}
    (hR : 879 ≤ R ∧ R < 886) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 880
  · exact erdos1011PriceN41S10A4L7Range879 (by omega) hJ hsub
  ·
    by_cases h : R < 882
    · exact erdos1011PriceN41S10A4L7Range880 (by omega) hJ hsub
    ·
      by_cases h : R < 883
      · exact erdos1011PriceN41S10A4L7Range882 (by omega) hJ hsub
      ·
        by_cases h : R < 884
        · exact erdos1011PriceN41S10A4L7Range883 (by omega) hJ hsub
        ·
          by_cases h : R < 885
          · exact erdos1011PriceN41S10A4L7Range884 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range885 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_51

end ProofLab.Erdos1011N41
