import ProofLab.Erdos1011PriceN41S10A4L7Range1010
import ProofLab.Erdos1011PriceN41S10A4L7Range1011
import ProofLab.Erdos1011PriceN41S10A4L7Range1012
import ProofLab.Erdos1011PriceN41S10A4L7Range1013
import ProofLab.Erdos1011PriceN41S10A4L7Range1014
import ProofLab.Erdos1011PriceN41S10A4L7Range1015

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_69 {R J : Nat}
    (hR : 1010 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 1011
  · exact erdos1011PriceN41S10A4L7Range1010 (by omega) hJ hsub
  ·
    by_cases h : R < 1012
    · exact erdos1011PriceN41S10A4L7Range1011 (by omega) hJ hsub
    ·
      by_cases h : R < 1013
      · exact erdos1011PriceN41S10A4L7Range1012 (by omega) hJ hsub
      ·
        by_cases h : R < 1014
        · exact erdos1011PriceN41S10A4L7Range1013 (by omega) hJ hsub
        ·
          by_cases h : R < 1015
          · exact erdos1011PriceN41S10A4L7Range1014 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range1015 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_69

end ProofLab.Erdos1011N41
