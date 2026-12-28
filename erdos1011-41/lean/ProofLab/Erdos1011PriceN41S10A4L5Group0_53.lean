import ProofLab.Erdos1011PriceN41S10A4L5Range832
import ProofLab.Erdos1011PriceN41S10A4L5Range837
import ProofLab.Erdos1011PriceN41S10A4L5Range839
import ProofLab.Erdos1011PriceN41S10A4L5Range841
import ProofLab.Erdos1011PriceN41S10A4L5Range843
import ProofLab.Erdos1011PriceN41S10A4L5Range845

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_53 {R J : Nat}
    (hR : 832 ≤ R ∧ R < 846) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 837
  · exact erdos1011PriceN41S10A4L5Range832 (by omega) hJ hsub
  ·
    by_cases h : R < 839
    · exact erdos1011PriceN41S10A4L5Range837 (by omega) hJ hsub
    ·
      by_cases h : R < 841
      · exact erdos1011PriceN41S10A4L5Range839 (by omega) hJ hsub
      ·
        by_cases h : R < 843
        · exact erdos1011PriceN41S10A4L5Range841 (by omega) hJ hsub
        ·
          by_cases h : R < 845
          · exact erdos1011PriceN41S10A4L5Range843 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range845 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_53

end ProofLab.Erdos1011N41
