import ProofLab.Erdos1011PriceN41S10A4L7Range913
import ProofLab.Erdos1011PriceN41S10A4L7Range915
import ProofLab.Erdos1011PriceN41S10A4L7Range917
import ProofLab.Erdos1011PriceN41S10A4L7Range918
import ProofLab.Erdos1011PriceN41S10A4L7Range919
import ProofLab.Erdos1011PriceN41S10A4L7Range920

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_55 {R J : Nat}
    (hR : 913 ≤ R ∧ R < 922) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 915
  · exact erdos1011PriceN41S10A4L7Range913 (by omega) hJ hsub
  ·
    by_cases h : R < 917
    · exact erdos1011PriceN41S10A4L7Range915 (by omega) hJ hsub
    ·
      by_cases h : R < 918
      · exact erdos1011PriceN41S10A4L7Range917 (by omega) hJ hsub
      ·
        by_cases h : R < 919
        · exact erdos1011PriceN41S10A4L7Range918 (by omega) hJ hsub
        ·
          by_cases h : R < 920
          · exact erdos1011PriceN41S10A4L7Range919 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range920 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_55

end ProofLab.Erdos1011N41
