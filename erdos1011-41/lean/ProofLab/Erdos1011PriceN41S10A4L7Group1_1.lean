import ProofLab.Erdos1011PriceN41S10A4L7Group0_6
import ProofLab.Erdos1011PriceN41S10A4L7Group0_7
import ProofLab.Erdos1011PriceN41S10A4L7Group0_8
import ProofLab.Erdos1011PriceN41S10A4L7Group0_9
import ProofLab.Erdos1011PriceN41S10A4L7Group0_10
import ProofLab.Erdos1011PriceN41S10A4L7Group0_11

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group1_1 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 377) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 253
  · exact erdos1011PriceN41S10A4L7Group0_6 (by omega) hJ hsub
  ·
    by_cases h : R < 285
    · exact erdos1011PriceN41S10A4L7Group0_7 (by omega) hJ hsub
    ·
      by_cases h : R < 314
      · exact erdos1011PriceN41S10A4L7Group0_8 (by omega) hJ hsub
      ·
        by_cases h : R < 340
        · exact erdos1011PriceN41S10A4L7Group0_9 (by omega) hJ hsub
        ·
          by_cases h : R < 359
          · exact erdos1011PriceN41S10A4L7Group0_10 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group0_11 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group1_1

end ProofLab.Erdos1011N41
