import ProofLab.Erdos1011PriceN41S10A4L5Range988
import ProofLab.Erdos1011PriceN41S10A4L5Range989
import ProofLab.Erdos1011PriceN41S10A4L5Range990
import ProofLab.Erdos1011PriceN41S10A4L5Range991
import ProofLab.Erdos1011PriceN41S10A4L5Range992
import ProofLab.Erdos1011PriceN41S10A4L5Range993

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_73 {R J : Nat}
    (hR : 988 ≤ R ∧ R < 994) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 989
  · exact erdos1011PriceN41S10A4L5Range988 (by omega) hJ hsub
  ·
    by_cases h : R < 990
    · exact erdos1011PriceN41S10A4L5Range989 (by omega) hJ hsub
    ·
      by_cases h : R < 991
      · exact erdos1011PriceN41S10A4L5Range990 (by omega) hJ hsub
      ·
        by_cases h : R < 992
        · exact erdos1011PriceN41S10A4L5Range991 (by omega) hJ hsub
        ·
          by_cases h : R < 993
          · exact erdos1011PriceN41S10A4L5Range992 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range993 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_73

end ProofLab.Erdos1011N41
