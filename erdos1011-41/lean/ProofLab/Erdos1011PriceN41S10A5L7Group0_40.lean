import ProofLab.Erdos1011PriceN41S10A5L7Range755
import ProofLab.Erdos1011PriceN41S10A5L7Range756
import ProofLab.Erdos1011PriceN41S10A5L7Range757
import ProofLab.Erdos1011PriceN41S10A5L7Range758
import ProofLab.Erdos1011PriceN41S10A5L7Range759
import ProofLab.Erdos1011PriceN41S10A5L7Range760

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_40 {R J : Nat}
    (hR : 755 ≤ R ∧ R < 761) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 756
  · exact erdos1011PriceN41S10A5L7Range755 (by omega) hJ hsub
  ·
    by_cases h : R < 757
    · exact erdos1011PriceN41S10A5L7Range756 (by omega) hJ hsub
    ·
      by_cases h : R < 758
      · exact erdos1011PriceN41S10A5L7Range757 (by omega) hJ hsub
      ·
        by_cases h : R < 759
        · exact erdos1011PriceN41S10A5L7Range758 (by omega) hJ hsub
        ·
          by_cases h : R < 760
          · exact erdos1011PriceN41S10A5L7Range759 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range760 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_40

end ProofLab.Erdos1011N41
