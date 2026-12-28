import ProofLab.Erdos1011PriceN41S10A4L9Range649
import ProofLab.Erdos1011PriceN41S10A4L9Range653
import ProofLab.Erdos1011PriceN41S10A4L9Range657
import ProofLab.Erdos1011PriceN41S10A4L9Range661
import ProofLab.Erdos1011PriceN41S10A4L9Range663
import ProofLab.Erdos1011PriceN41S10A4L9Range666

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_25 {R J : Nat}
    (hR : 649 ≤ R ∧ R < 669) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 653
  · exact erdos1011PriceN41S10A4L9Range649 (by omega) hJ hsub
  ·
    by_cases h : R < 657
    · exact erdos1011PriceN41S10A4L9Range653 (by omega) hJ hsub
    ·
      by_cases h : R < 661
      · exact erdos1011PriceN41S10A4L9Range657 (by omega) hJ hsub
      ·
        by_cases h : R < 663
        · exact erdos1011PriceN41S10A4L9Range661 (by omega) hJ hsub
        ·
          by_cases h : R < 666
          · exact erdos1011PriceN41S10A4L9Range663 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range666 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_25

end ProofLab.Erdos1011N41
