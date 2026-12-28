import ProofLab.Erdos1011PriceN41S10A4L7Range478
import ProofLab.Erdos1011PriceN41S10A4L7Range479
import ProofLab.Erdos1011PriceN41S10A4L7Range480
import ProofLab.Erdos1011PriceN41S10A4L7Range483
import ProofLab.Erdos1011PriceN41S10A4L7Range485
import ProofLab.Erdos1011PriceN41S10A4L7Range487

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_20 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 489) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 479
  · exact erdos1011PriceN41S10A4L7Range478 (by omega) hJ hsub
  ·
    by_cases h : R < 480
    · exact erdos1011PriceN41S10A4L7Range479 (by omega) hJ hsub
    ·
      by_cases h : R < 483
      · exact erdos1011PriceN41S10A4L7Range480 (by omega) hJ hsub
      ·
        by_cases h : R < 485
        · exact erdos1011PriceN41S10A4L7Range483 (by omega) hJ hsub
        ·
          by_cases h : R < 487
          · exact erdos1011PriceN41S10A4L7Range485 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range487 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_20

end ProofLab.Erdos1011N41
