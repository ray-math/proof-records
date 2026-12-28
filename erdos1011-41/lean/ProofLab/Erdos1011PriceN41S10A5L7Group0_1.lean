import ProofLab.Erdos1011PriceN41S10A5L7Range75
import ProofLab.Erdos1011PriceN41S10A5L7Range85
import ProofLab.Erdos1011PriceN41S10A5L7Range92
import ProofLab.Erdos1011PriceN41S10A5L7Range100
import ProofLab.Erdos1011PriceN41S10A5L7Range108
import ProofLab.Erdos1011PriceN41S10A5L7Range115

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_1 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 121) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 85
  · exact erdos1011PriceN41S10A5L7Range75 (by omega) hJ hsub
  ·
    by_cases h : R < 92
    · exact erdos1011PriceN41S10A5L7Range85 (by omega) hJ hsub
    ·
      by_cases h : R < 100
      · exact erdos1011PriceN41S10A5L7Range92 (by omega) hJ hsub
      ·
        by_cases h : R < 108
        · exact erdos1011PriceN41S10A5L7Range100 (by omega) hJ hsub
        ·
          by_cases h : R < 115
          · exact erdos1011PriceN41S10A5L7Range108 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range115 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_1

end ProofLab.Erdos1011N41
