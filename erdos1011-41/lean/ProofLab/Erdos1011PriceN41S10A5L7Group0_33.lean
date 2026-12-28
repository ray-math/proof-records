import ProofLab.Erdos1011PriceN41S10A5L7Range689
import ProofLab.Erdos1011PriceN41S10A5L7Range691
import ProofLab.Erdos1011PriceN41S10A5L7Range693
import ProofLab.Erdos1011PriceN41S10A5L7Range694
import ProofLab.Erdos1011PriceN41S10A5L7Range695
import ProofLab.Erdos1011PriceN41S10A5L7Range697

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_33 {R J : Nat}
    (hR : 689 ≤ R ∧ R < 699) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 691
  · exact erdos1011PriceN41S10A5L7Range689 (by omega) hJ hsub
  ·
    by_cases h : R < 693
    · exact erdos1011PriceN41S10A5L7Range691 (by omega) hJ hsub
    ·
      by_cases h : R < 694
      · exact erdos1011PriceN41S10A5L7Range693 (by omega) hJ hsub
      ·
        by_cases h : R < 695
        · exact erdos1011PriceN41S10A5L7Range694 (by omega) hJ hsub
        ·
          by_cases h : R < 697
          · exact erdos1011PriceN41S10A5L7Range695 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range697 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_33

end ProofLab.Erdos1011N41
