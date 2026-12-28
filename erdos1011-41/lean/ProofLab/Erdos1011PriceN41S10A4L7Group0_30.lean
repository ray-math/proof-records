import ProofLab.Erdos1011PriceN41S10A4L7Range643
import ProofLab.Erdos1011PriceN41S10A4L7Range649
import ProofLab.Erdos1011PriceN41S10A4L7Range653
import ProofLab.Erdos1011PriceN41S10A4L7Range657
import ProofLab.Erdos1011PriceN41S10A4L7Range661
import ProofLab.Erdos1011PriceN41S10A4L7Range663

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_30 {R J : Nat}
    (hR : 643 ≤ R ∧ R < 666) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 649
  · exact erdos1011PriceN41S10A4L7Range643 (by omega) hJ hsub
  ·
    by_cases h : R < 653
    · exact erdos1011PriceN41S10A4L7Range649 (by omega) hJ hsub
    ·
      by_cases h : R < 657
      · exact erdos1011PriceN41S10A4L7Range653 (by omega) hJ hsub
      ·
        by_cases h : R < 661
        · exact erdos1011PriceN41S10A4L7Range657 (by omega) hJ hsub
        ·
          by_cases h : R < 663
          · exact erdos1011PriceN41S10A4L7Range661 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range663 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_30

end ProofLab.Erdos1011N41
