import ProofLab.Erdos1011PriceN41S10A4L7Range666
import ProofLab.Erdos1011PriceN41S10A4L7Range669
import ProofLab.Erdos1011PriceN41S10A4L7Range671
import ProofLab.Erdos1011PriceN41S10A4L7Range674
import ProofLab.Erdos1011PriceN41S10A4L7Range677
import ProofLab.Erdos1011PriceN41S10A4L7Range679

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_31 {R J : Nat}
    (hR : 666 ≤ R ∧ R < 681) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 669
  · exact erdos1011PriceN41S10A4L7Range666 (by omega) hJ hsub
  ·
    by_cases h : R < 671
    · exact erdos1011PriceN41S10A4L7Range669 (by omega) hJ hsub
    ·
      by_cases h : R < 674
      · exact erdos1011PriceN41S10A4L7Range671 (by omega) hJ hsub
      ·
        by_cases h : R < 677
        · exact erdos1011PriceN41S10A4L7Range674 (by omega) hJ hsub
        ·
          by_cases h : R < 679
          · exact erdos1011PriceN41S10A4L7Range677 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range679 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_31

end ProofLab.Erdos1011N41
