import ProofLab.Erdos1011PriceN41S10A4L5Range954
import ProofLab.Erdos1011PriceN41S10A4L5Range955
import ProofLab.Erdos1011PriceN41S10A4L5Range956
import ProofLab.Erdos1011PriceN41S10A4L5Range957
import ProofLab.Erdos1011PriceN41S10A4L5Range958
import ProofLab.Erdos1011PriceN41S10A4L5Range959

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_68 {R J : Nat}
    (hR : 954 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 955
  · exact erdos1011PriceN41S10A4L5Range954 (by omega) hJ hsub
  ·
    by_cases h : R < 956
    · exact erdos1011PriceN41S10A4L5Range955 (by omega) hJ hsub
    ·
      by_cases h : R < 957
      · exact erdos1011PriceN41S10A4L5Range956 (by omega) hJ hsub
      ·
        by_cases h : R < 958
        · exact erdos1011PriceN41S10A4L5Range957 (by omega) hJ hsub
        ·
          by_cases h : R < 959
          · exact erdos1011PriceN41S10A4L5Range958 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range959 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_68

end ProofLab.Erdos1011N41
