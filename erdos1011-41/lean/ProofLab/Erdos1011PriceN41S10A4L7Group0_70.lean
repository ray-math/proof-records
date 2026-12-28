import ProofLab.Erdos1011PriceN41S10A4L7Range1016
import ProofLab.Erdos1011PriceN41S10A4L7Range1017
import ProofLab.Erdos1011PriceN41S10A4L7Range1018
import ProofLab.Erdos1011PriceN41S10A4L7Range1019
import ProofLab.Erdos1011PriceN41S10A4L7Range1020
import ProofLab.Erdos1011PriceN41S10A4L7Range1021

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_70 {R J : Nat}
    (hR : 1016 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 1017
  · exact erdos1011PriceN41S10A4L7Range1016 (by omega) hJ hsub
  ·
    by_cases h : R < 1018
    · exact erdos1011PriceN41S10A4L7Range1017 (by omega) hJ hsub
    ·
      by_cases h : R < 1019
      · exact erdos1011PriceN41S10A4L7Range1018 (by omega) hJ hsub
      ·
        by_cases h : R < 1020
        · exact erdos1011PriceN41S10A4L7Range1019 (by omega) hJ hsub
        ·
          by_cases h : R < 1021
          · exact erdos1011PriceN41S10A4L7Range1020 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range1021 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_70

end ProofLab.Erdos1011N41
