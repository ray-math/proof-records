import ProofLab.Erdos1011PriceN41S10A5L7Range876
import ProofLab.Erdos1011PriceN41S10A5L7Range877
import ProofLab.Erdos1011PriceN41S10A5L7Range878
import ProofLab.Erdos1011PriceN41S10A5L7Range879
import ProofLab.Erdos1011PriceN41S10A5L7Range880
import ProofLab.Erdos1011PriceN41S10A5L7Range882

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_51 {R J : Nat}
    (hR : 876 ≤ R ∧ R < 883) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 877
  · exact erdos1011PriceN41S10A5L7Range876 (by omega) hJ hsub
  ·
    by_cases h : R < 878
    · exact erdos1011PriceN41S10A5L7Range877 (by omega) hJ hsub
    ·
      by_cases h : R < 879
      · exact erdos1011PriceN41S10A5L7Range878 (by omega) hJ hsub
      ·
        by_cases h : R < 880
        · exact erdos1011PriceN41S10A5L7Range879 (by omega) hJ hsub
        ·
          by_cases h : R < 882
          · exact erdos1011PriceN41S10A5L7Range880 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range882 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_51

end ProofLab.Erdos1011N41
