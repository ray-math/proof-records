import ProofLab.Erdos1011PriceN41S10A4L9Range693
import ProofLab.Erdos1011PriceN41S10A4L9Range695
import ProofLab.Erdos1011PriceN41S10A4L9Range697
import ProofLab.Erdos1011PriceN41S10A4L9Range699
import ProofLab.Erdos1011PriceN41S10A4L9Range700
import ProofLab.Erdos1011PriceN41S10A4L9Range701

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_28 {R J : Nat}
    (hR : 693 ≤ R ∧ R < 702) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 695
  · exact erdos1011PriceN41S10A4L9Range693 (by omega) hJ hsub
  ·
    by_cases h : R < 697
    · exact erdos1011PriceN41S10A4L9Range695 (by omega) hJ hsub
    ·
      by_cases h : R < 699
      · exact erdos1011PriceN41S10A4L9Range697 (by omega) hJ hsub
      ·
        by_cases h : R < 700
        · exact erdos1011PriceN41S10A4L9Range699 (by omega) hJ hsub
        ·
          by_cases h : R < 701
          · exact erdos1011PriceN41S10A4L9Range700 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range701 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_28

end ProofLab.Erdos1011N41
