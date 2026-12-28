import ProofLab.Erdos1011PriceN41S10A4L9Range740
import ProofLab.Erdos1011PriceN41S10A4L9Range742
import ProofLab.Erdos1011PriceN41S10A4L9Range744
import ProofLab.Erdos1011PriceN41S10A4L9Range746
import ProofLab.Erdos1011PriceN41S10A4L9Range747
import ProofLab.Erdos1011PriceN41S10A4L9Range748

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_32 {R J : Nat}
    (hR : 740 ≤ R ∧ R < 749) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 742
  · exact erdos1011PriceN41S10A4L9Range740 (by omega) hJ hsub
  ·
    by_cases h : R < 744
    · exact erdos1011PriceN41S10A4L9Range742 (by omega) hJ hsub
    ·
      by_cases h : R < 746
      · exact erdos1011PriceN41S10A4L9Range744 (by omega) hJ hsub
      ·
        by_cases h : R < 747
        · exact erdos1011PriceN41S10A4L9Range746 (by omega) hJ hsub
        ·
          by_cases h : R < 748
          · exact erdos1011PriceN41S10A4L9Range747 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range748 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_32

end ProofLab.Erdos1011N41
