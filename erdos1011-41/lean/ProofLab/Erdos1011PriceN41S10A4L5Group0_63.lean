import ProofLab.Erdos1011PriceN41S10A4L5Range919
import ProofLab.Erdos1011PriceN41S10A4L5Range920
import ProofLab.Erdos1011PriceN41S10A4L5Range922
import ProofLab.Erdos1011PriceN41S10A4L5Range923
import ProofLab.Erdos1011PriceN41S10A4L5Range924
import ProofLab.Erdos1011PriceN41S10A4L5Range925

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_63 {R J : Nat}
    (hR : 919 ≤ R ∧ R < 926) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 920
  · exact erdos1011PriceN41S10A4L5Range919 (by omega) hJ hsub
  ·
    by_cases h : R < 922
    · exact erdos1011PriceN41S10A4L5Range920 (by omega) hJ hsub
    ·
      by_cases h : R < 923
      · exact erdos1011PriceN41S10A4L5Range922 (by omega) hJ hsub
      ·
        by_cases h : R < 924
        · exact erdos1011PriceN41S10A4L5Range923 (by omega) hJ hsub
        ·
          by_cases h : R < 925
          · exact erdos1011PriceN41S10A4L5Range924 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range925 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_63

end ProofLab.Erdos1011N41
