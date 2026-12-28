import ProofLab.Erdos1011PriceN41S10A5L7Range791
import ProofLab.Erdos1011PriceN41S10A5L7Range794
import ProofLab.Erdos1011PriceN41S10A5L7Range797
import ProofLab.Erdos1011PriceN41S10A5L7Range799
import ProofLab.Erdos1011PriceN41S10A5L7Range802
import ProofLab.Erdos1011PriceN41S10A5L7Range805

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_43 {R J : Nat}
    (hR : 791 ≤ R ∧ R < 807) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 794
  · exact erdos1011PriceN41S10A5L7Range791 (by omega) hJ hsub
  ·
    by_cases h : R < 797
    · exact erdos1011PriceN41S10A5L7Range794 (by omega) hJ hsub
    ·
      by_cases h : R < 799
      · exact erdos1011PriceN41S10A5L7Range797 (by omega) hJ hsub
      ·
        by_cases h : R < 802
        · exact erdos1011PriceN41S10A5L7Range799 (by omega) hJ hsub
        ·
          by_cases h : R < 805
          · exact erdos1011PriceN41S10A5L7Range802 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range805 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_43

end ProofLab.Erdos1011N41
