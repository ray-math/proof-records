import ProofLab.Erdos1011PriceN41S10A4L7Range681
import ProofLab.Erdos1011PriceN41S10A4L7Range683
import ProofLab.Erdos1011PriceN41S10A4L7Range685
import ProofLab.Erdos1011PriceN41S10A4L7Range686
import ProofLab.Erdos1011PriceN41S10A4L7Range687
import ProofLab.Erdos1011PriceN41S10A4L7Range689

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_32 {R J : Nat}
    (hR : 681 ≤ R ∧ R < 691) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 683
  · exact erdos1011PriceN41S10A4L7Range681 (by omega) hJ hsub
  ·
    by_cases h : R < 685
    · exact erdos1011PriceN41S10A4L7Range683 (by omega) hJ hsub
    ·
      by_cases h : R < 686
      · exact erdos1011PriceN41S10A4L7Range685 (by omega) hJ hsub
      ·
        by_cases h : R < 687
        · exact erdos1011PriceN41S10A4L7Range686 (by omega) hJ hsub
        ·
          by_cases h : R < 689
          · exact erdos1011PriceN41S10A4L7Range687 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range689 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_32

end ProofLab.Erdos1011N41
