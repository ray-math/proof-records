import ProofLab.Erdos1011PriceN41S10A5L7Range663
import ProofLab.Erdos1011PriceN41S10A5L7Range666
import ProofLab.Erdos1011PriceN41S10A5L7Range669
import ProofLab.Erdos1011PriceN41S10A5L7Range671
import ProofLab.Erdos1011PriceN41S10A5L7Range674
import ProofLab.Erdos1011PriceN41S10A5L7Range677

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_31 {R J : Nat}
    (hR : 663 ≤ R ∧ R < 679) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 666
  · exact erdos1011PriceN41S10A5L7Range663 (by omega) hJ hsub
  ·
    by_cases h : R < 669
    · exact erdos1011PriceN41S10A5L7Range666 (by omega) hJ hsub
    ·
      by_cases h : R < 671
      · exact erdos1011PriceN41S10A5L7Range669 (by omega) hJ hsub
      ·
        by_cases h : R < 674
        · exact erdos1011PriceN41S10A5L7Range671 (by omega) hJ hsub
        ·
          by_cases h : R < 677
          · exact erdos1011PriceN41S10A5L7Range674 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range677 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_31

end ProofLab.Erdos1011N41
