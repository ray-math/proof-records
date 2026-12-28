import ProofLab.Erdos1011PriceN41S10A4L7Group0_18
import ProofLab.Erdos1011PriceN41S10A4L7Group0_19
import ProofLab.Erdos1011PriceN41S10A4L7Group0_20
import ProofLab.Erdos1011PriceN41S10A4L7Group0_21
import ProofLab.Erdos1011PriceN41S10A4L7Group0_22
import ProofLab.Erdos1011PriceN41S10A4L7Group0_23

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group1_3 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 471
  · exact erdos1011PriceN41S10A4L7Group0_18 (by omega) hJ hsub
  ·
    by_cases h : R < 478
    · exact erdos1011PriceN41S10A4L7Group0_19 (by omega) hJ hsub
    ·
      by_cases h : R < 489
      · exact erdos1011PriceN41S10A4L7Group0_20 (by omega) hJ hsub
      ·
        by_cases h : R < 495
        · exact erdos1011PriceN41S10A4L7Group0_21 (by omega) hJ hsub
        ·
          by_cases h : R < 502
          · exact erdos1011PriceN41S10A4L7Group0_22 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group0_23 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group1_3

end ProofLab.Erdos1011N41
