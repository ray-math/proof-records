import ProofLab.Erdos1011PriceN41S10A4L7Range726
import ProofLab.Erdos1011PriceN41S10A4L7Range727
import ProofLab.Erdos1011PriceN41S10A4L7Range728
import ProofLab.Erdos1011PriceN41S10A4L7Range730
import ProofLab.Erdos1011PriceN41S10A4L7Range731
import ProofLab.Erdos1011PriceN41S10A4L7Range732

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_36 {R J : Nat}
    (hR : 726 ≤ R ∧ R < 733) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 727
  · exact erdos1011PriceN41S10A4L7Range726 (by omega) hJ hsub
  ·
    by_cases h : R < 728
    · exact erdos1011PriceN41S10A4L7Range727 (by omega) hJ hsub
    ·
      by_cases h : R < 730
      · exact erdos1011PriceN41S10A4L7Range728 (by omega) hJ hsub
      ·
        by_cases h : R < 731
        · exact erdos1011PriceN41S10A4L7Range730 (by omega) hJ hsub
        ·
          by_cases h : R < 732
          · exact erdos1011PriceN41S10A4L7Range731 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range732 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_36

end ProofLab.Erdos1011N41
