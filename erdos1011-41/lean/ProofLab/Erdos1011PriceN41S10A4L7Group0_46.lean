import ProofLab.Erdos1011PriceN41S10A4L7Range830
import ProofLab.Erdos1011PriceN41S10A4L7Range831
import ProofLab.Erdos1011PriceN41S10A4L7Range832
import ProofLab.Erdos1011PriceN41S10A4L7Range837
import ProofLab.Erdos1011PriceN41S10A4L7Range840
import ProofLab.Erdos1011PriceN41S10A4L7Range843

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_46 {R J : Nat}
    (hR : 830 ≤ R ∧ R < 845) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 831
  · exact erdos1011PriceN41S10A4L7Range830 (by omega) hJ hsub
  ·
    by_cases h : R < 832
    · exact erdos1011PriceN41S10A4L7Range831 (by omega) hJ hsub
    ·
      by_cases h : R < 837
      · exact erdos1011PriceN41S10A4L7Range832 (by omega) hJ hsub
      ·
        by_cases h : R < 840
        · exact erdos1011PriceN41S10A4L7Range837 (by omega) hJ hsub
        ·
          by_cases h : R < 843
          · exact erdos1011PriceN41S10A4L7Range840 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range843 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_46

end ProofLab.Erdos1011N41
