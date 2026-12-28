import ProofLab.Erdos1011PriceN41S10A4L7Range691
import ProofLab.Erdos1011PriceN41S10A4L7Range693
import ProofLab.Erdos1011PriceN41S10A4L7Range695
import ProofLab.Erdos1011PriceN41S10A4L7Range697
import ProofLab.Erdos1011PriceN41S10A4L7Range699
import ProofLab.Erdos1011PriceN41S10A4L7Range700

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_33 {R J : Nat}
    (hR : 691 ≤ R ∧ R < 701) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 693
  · exact erdos1011PriceN41S10A4L7Range691 (by omega) hJ hsub
  ·
    by_cases h : R < 695
    · exact erdos1011PriceN41S10A4L7Range693 (by omega) hJ hsub
    ·
      by_cases h : R < 697
      · exact erdos1011PriceN41S10A4L7Range695 (by omega) hJ hsub
      ·
        by_cases h : R < 699
        · exact erdos1011PriceN41S10A4L7Range697 (by omega) hJ hsub
        ·
          by_cases h : R < 700
          · exact erdos1011PriceN41S10A4L7Range699 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range700 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_33

end ProofLab.Erdos1011N41
