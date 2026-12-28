import ProofLab.Erdos1011PriceN41S10A4L5Range969
import ProofLab.Erdos1011PriceN41S10A4L5Range970
import ProofLab.Erdos1011PriceN41S10A4L5Range971
import ProofLab.Erdos1011PriceN41S10A4L5Range972
import ProofLab.Erdos1011PriceN41S10A4L5Range973
import ProofLab.Erdos1011PriceN41S10A4L5Range974

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_70 {R J : Nat}
    (hR : 969 ≤ R ∧ R < 975) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 970
  · exact erdos1011PriceN41S10A4L5Range969 (by omega) hJ hsub
  ·
    by_cases h : R < 971
    · exact erdos1011PriceN41S10A4L5Range970 (by omega) hJ hsub
    ·
      by_cases h : R < 972
      · exact erdos1011PriceN41S10A4L5Range971 (by omega) hJ hsub
      ·
        by_cases h : R < 973
        · exact erdos1011PriceN41S10A4L5Range972 (by omega) hJ hsub
        ·
          by_cases h : R < 974
          · exact erdos1011PriceN41S10A4L5Range973 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range974 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_70

end ProofLab.Erdos1011N41
