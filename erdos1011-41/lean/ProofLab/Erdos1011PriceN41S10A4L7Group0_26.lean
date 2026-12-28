import ProofLab.Erdos1011PriceN41S10A4L7Range566
import ProofLab.Erdos1011PriceN41S10A4L7Range570
import ProofLab.Erdos1011PriceN41S10A4L7Range573
import ProofLab.Erdos1011PriceN41S10A4L7Range575
import ProofLab.Erdos1011PriceN41S10A4L7Range581
import ProofLab.Erdos1011PriceN41S10A4L7Range587

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_26 {R J : Nat}
    (hR : 566 ≤ R ∧ R < 591) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 570
  · exact erdos1011PriceN41S10A4L7Range566 (by omega) hJ hsub
  ·
    by_cases h : R < 573
    · exact erdos1011PriceN41S10A4L7Range570 (by omega) hJ hsub
    ·
      by_cases h : R < 575
      · exact erdos1011PriceN41S10A4L7Range573 (by omega) hJ hsub
      ·
        by_cases h : R < 581
        · exact erdos1011PriceN41S10A4L7Range575 (by omega) hJ hsub
        ·
          by_cases h : R < 587
          · exact erdos1011PriceN41S10A4L7Range581 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range587 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_26

end ProofLab.Erdos1011N41
