import ProofLab.Erdos1011PriceN41S10A4L5Range948
import ProofLab.Erdos1011PriceN41S10A4L5Range949
import ProofLab.Erdos1011PriceN41S10A4L5Range950
import ProofLab.Erdos1011PriceN41S10A4L5Range951
import ProofLab.Erdos1011PriceN41S10A4L5Range952
import ProofLab.Erdos1011PriceN41S10A4L5Range953

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_67 {R J : Nat}
    (hR : 948 ≤ R ∧ R < 954) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 949
  · exact erdos1011PriceN41S10A4L5Range948 (by omega) hJ hsub
  ·
    by_cases h : R < 950
    · exact erdos1011PriceN41S10A4L5Range949 (by omega) hJ hsub
    ·
      by_cases h : R < 951
      · exact erdos1011PriceN41S10A4L5Range950 (by omega) hJ hsub
      ·
        by_cases h : R < 952
        · exact erdos1011PriceN41S10A4L5Range951 (by omega) hJ hsub
        ·
          by_cases h : R < 953
          · exact erdos1011PriceN41S10A4L5Range952 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range953 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_67

end ProofLab.Erdos1011N41
