import ProofLab.Erdos1011PriceN41S10A4L7Range797
import ProofLab.Erdos1011PriceN41S10A4L7Range799
import ProofLab.Erdos1011PriceN41S10A4L7Range802
import ProofLab.Erdos1011PriceN41S10A4L7Range805
import ProofLab.Erdos1011PriceN41S10A4L7Range807
import ProofLab.Erdos1011PriceN41S10A4L7Range809

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_43 {R J : Nat}
    (hR : 797 ≤ R ∧ R < 811) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 799
  · exact erdos1011PriceN41S10A4L7Range797 (by omega) hJ hsub
  ·
    by_cases h : R < 802
    · exact erdos1011PriceN41S10A4L7Range799 (by omega) hJ hsub
    ·
      by_cases h : R < 805
      · exact erdos1011PriceN41S10A4L7Range802 (by omega) hJ hsub
      ·
        by_cases h : R < 807
        · exact erdos1011PriceN41S10A4L7Range805 (by omega) hJ hsub
        ·
          by_cases h : R < 809
          · exact erdos1011PriceN41S10A4L7Range807 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range809 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_43

end ProofLab.Erdos1011N41
