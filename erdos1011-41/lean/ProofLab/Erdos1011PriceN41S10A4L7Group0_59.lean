import ProofLab.Erdos1011PriceN41S10A4L7Range943
import ProofLab.Erdos1011PriceN41S10A4L7Range944
import ProofLab.Erdos1011PriceN41S10A4L7Range946
import ProofLab.Erdos1011PriceN41S10A4L7Range947
import ProofLab.Erdos1011PriceN41S10A4L7Range948
import ProofLab.Erdos1011PriceN41S10A4L7Range949

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_59 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 950) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 944
  · exact erdos1011PriceN41S10A4L7Range943 (by omega) hJ hsub
  ·
    by_cases h : R < 946
    · exact erdos1011PriceN41S10A4L7Range944 (by omega) hJ hsub
    ·
      by_cases h : R < 947
      · exact erdos1011PriceN41S10A4L7Range946 (by omega) hJ hsub
      ·
        by_cases h : R < 948
        · exact erdos1011PriceN41S10A4L7Range947 (by omega) hJ hsub
        ·
          by_cases h : R < 949
          · exact erdos1011PriceN41S10A4L7Range948 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range949 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_59

end ProofLab.Erdos1011N41
