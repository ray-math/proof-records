import ProofLab.Erdos1011PriceN41S10A4L7Range701
import ProofLab.Erdos1011PriceN41S10A4L7Range702
import ProofLab.Erdos1011PriceN41S10A4L7Range703
import ProofLab.Erdos1011PriceN41S10A4L7Range704
import ProofLab.Erdos1011PriceN41S10A4L7Range709
import ProofLab.Erdos1011PriceN41S10A4L7Range712

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_34 {R J : Nat}
    (hR : 701 ≤ R ∧ R < 715) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 702
  · exact erdos1011PriceN41S10A4L7Range701 (by omega) hJ hsub
  ·
    by_cases h : R < 703
    · exact erdos1011PriceN41S10A4L7Range702 (by omega) hJ hsub
    ·
      by_cases h : R < 704
      · exact erdos1011PriceN41S10A4L7Range703 (by omega) hJ hsub
      ·
        by_cases h : R < 709
        · exact erdos1011PriceN41S10A4L7Range704 (by omega) hJ hsub
        ·
          by_cases h : R < 712
          · exact erdos1011PriceN41S10A4L7Range709 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range712 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_34

end ProofLab.Erdos1011N41
