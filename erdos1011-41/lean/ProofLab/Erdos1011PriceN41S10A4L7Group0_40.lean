import ProofLab.Erdos1011PriceN41S10A4L7Range757
import ProofLab.Erdos1011PriceN41S10A4L7Range758
import ProofLab.Erdos1011PriceN41S10A4L7Range759
import ProofLab.Erdos1011PriceN41S10A4L7Range760
import ProofLab.Erdos1011PriceN41S10A4L7Range761
import ProofLab.Erdos1011PriceN41S10A4L7Range762

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_40 {R J : Nat}
    (hR : 757 ≤ R ∧ R < 763) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 758
  · exact erdos1011PriceN41S10A4L7Range757 (by omega) hJ hsub
  ·
    by_cases h : R < 759
    · exact erdos1011PriceN41S10A4L7Range758 (by omega) hJ hsub
    ·
      by_cases h : R < 760
      · exact erdos1011PriceN41S10A4L7Range759 (by omega) hJ hsub
      ·
        by_cases h : R < 761
        · exact erdos1011PriceN41S10A4L7Range760 (by omega) hJ hsub
        ·
          by_cases h : R < 762
          · exact erdos1011PriceN41S10A4L7Range761 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range762 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_40

end ProofLab.Erdos1011N41
