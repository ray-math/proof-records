import ProofLab.Erdos1011PriceN41S10A4L5Range754
import ProofLab.Erdos1011PriceN41S10A4L5Range755
import ProofLab.Erdos1011PriceN41S10A4L5Range756
import ProofLab.Erdos1011PriceN41S10A4L5Range757
import ProofLab.Erdos1011PriceN41S10A4L5Range758
import ProofLab.Erdos1011PriceN41S10A4L5Range759

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_46 {R J : Nat}
    (hR : 754 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 755
  · exact erdos1011PriceN41S10A4L5Range754 (by omega) hJ hsub
  ·
    by_cases h : R < 756
    · exact erdos1011PriceN41S10A4L5Range755 (by omega) hJ hsub
    ·
      by_cases h : R < 757
      · exact erdos1011PriceN41S10A4L5Range756 (by omega) hJ hsub
      ·
        by_cases h : R < 758
        · exact erdos1011PriceN41S10A4L5Range757 (by omega) hJ hsub
        ·
          by_cases h : R < 759
          · exact erdos1011PriceN41S10A4L5Range758 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range759 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_46

end ProofLab.Erdos1011N41
