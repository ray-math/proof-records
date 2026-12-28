import ProofLab.Erdos1011PriceN41S10A5L7Range817
import ProofLab.Erdos1011PriceN41S10A5L7Range819
import ProofLab.Erdos1011PriceN41S10A5L7Range821
import ProofLab.Erdos1011PriceN41S10A5L7Range822
import ProofLab.Erdos1011PriceN41S10A5L7Range823
import ProofLab.Erdos1011PriceN41S10A5L7Range825

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_45 {R J : Nat}
    (hR : 817 ≤ R ∧ R < 827) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 819
  · exact erdos1011PriceN41S10A5L7Range817 (by omega) hJ hsub
  ·
    by_cases h : R < 821
    · exact erdos1011PriceN41S10A5L7Range819 (by omega) hJ hsub
    ·
      by_cases h : R < 822
      · exact erdos1011PriceN41S10A5L7Range821 (by omega) hJ hsub
      ·
        by_cases h : R < 823
        · exact erdos1011PriceN41S10A5L7Range822 (by omega) hJ hsub
        ·
          by_cases h : R < 825
          · exact erdos1011PriceN41S10A5L7Range823 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range825 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_45

end ProofLab.Erdos1011N41
