import ProofLab.Erdos1011PriceN41S10A5L7Range767
import ProofLab.Erdos1011PriceN41S10A5L7Range768
import ProofLab.Erdos1011PriceN41S10A5L7Range776
import ProofLab.Erdos1011PriceN41S10A5L7Range781
import ProofLab.Erdos1011PriceN41S10A5L7Range785
import ProofLab.Erdos1011PriceN41S10A5L7Range789

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_42 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 791) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 768
  · exact erdos1011PriceN41S10A5L7Range767 (by omega) hJ hsub
  ·
    by_cases h : R < 776
    · exact erdos1011PriceN41S10A5L7Range768 (by omega) hJ hsub
    ·
      by_cases h : R < 781
      · exact erdos1011PriceN41S10A5L7Range776 (by omega) hJ hsub
      ·
        by_cases h : R < 785
        · exact erdos1011PriceN41S10A5L7Range781 (by omega) hJ hsub
        ·
          by_cases h : R < 789
          · exact erdos1011PriceN41S10A5L7Range785 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range789 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_42

end ProofLab.Erdos1011N41
