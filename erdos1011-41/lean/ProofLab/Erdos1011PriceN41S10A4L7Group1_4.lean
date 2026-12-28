import ProofLab.Erdos1011PriceN41S10A4L7Group0_24
import ProofLab.Erdos1011PriceN41S10A4L7Group0_25
import ProofLab.Erdos1011PriceN41S10A4L7Group0_26
import ProofLab.Erdos1011PriceN41S10A4L7Group0_27
import ProofLab.Erdos1011PriceN41S10A4L7Group0_28
import ProofLab.Erdos1011PriceN41S10A4L7Group0_29

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group1_4 {R J : Nat}
    (hR : 508 ≤ R ∧ R < 643) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 534
  · exact erdos1011PriceN41S10A4L7Group0_24 (by omega) hJ hsub
  ·
    by_cases h : R < 566
    · exact erdos1011PriceN41S10A4L7Group0_25 (by omega) hJ hsub
    ·
      by_cases h : R < 591
      · exact erdos1011PriceN41S10A4L7Group0_26 (by omega) hJ hsub
      ·
        by_cases h : R < 611
        · exact erdos1011PriceN41S10A4L7Group0_27 (by omega) hJ hsub
        ·
          by_cases h : R < 631
          · exact erdos1011PriceN41S10A4L7Group0_28 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group0_29 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group1_4

end ProofLab.Erdos1011N41
