import ProofLab.Erdos1011PriceN41S10A4L7Range733
import ProofLab.Erdos1011PriceN41S10A4L7Range734
import ProofLab.Erdos1011PriceN41S10A4L7Range735
import ProofLab.Erdos1011PriceN41S10A4L7Range736
import ProofLab.Erdos1011PriceN41S10A4L7Range739
import ProofLab.Erdos1011PriceN41S10A4L7Range741

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_37 {R J : Nat}
    (hR : 733 ≤ R ∧ R < 743) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 734
  · exact erdos1011PriceN41S10A4L7Range733 (by omega) hJ hsub
  ·
    by_cases h : R < 735
    · exact erdos1011PriceN41S10A4L7Range734 (by omega) hJ hsub
    ·
      by_cases h : R < 736
      · exact erdos1011PriceN41S10A4L7Range735 (by omega) hJ hsub
      ·
        by_cases h : R < 739
        · exact erdos1011PriceN41S10A4L7Range736 (by omega) hJ hsub
        ·
          by_cases h : R < 741
          · exact erdos1011PriceN41S10A4L7Range739 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range741 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_37

end ProofLab.Erdos1011N41
