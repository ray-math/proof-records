import ProofLab.Erdos1011PriceN41S10A4L9Range1013
import ProofLab.Erdos1011PriceN41S10A4L9Range1014
import ProofLab.Erdos1011PriceN41S10A4L9Range1015
import ProofLab.Erdos1011PriceN41S10A4L9Range1016
import ProofLab.Erdos1011PriceN41S10A4L9Range1017
import ProofLab.Erdos1011PriceN41S10A4L9Range1018

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_59 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 1014
  · exact erdos1011PriceN41S10A4L9Range1013 (by omega) hJ hsub
  ·
    by_cases h : R < 1015
    · exact erdos1011PriceN41S10A4L9Range1014 (by omega) hJ hsub
    ·
      by_cases h : R < 1016
      · exact erdos1011PriceN41S10A4L9Range1015 (by omega) hJ hsub
      ·
        by_cases h : R < 1017
        · exact erdos1011PriceN41S10A4L9Range1016 (by omega) hJ hsub
        ·
          by_cases h : R < 1018
          · exact erdos1011PriceN41S10A4L9Range1017 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range1018 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_59

end ProofLab.Erdos1011N41
