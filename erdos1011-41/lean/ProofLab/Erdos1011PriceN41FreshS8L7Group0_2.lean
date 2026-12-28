import ProofLab.Erdos1011PriceN41FreshS8L7Range75
import ProofLab.Erdos1011PriceN41FreshS8L7Range79
import ProofLab.Erdos1011PriceN41FreshS8L7Range84
import ProofLab.Erdos1011PriceN41FreshS8L7Range87
import ProofLab.Erdos1011PriceN41FreshS8L7Range91
import ProofLab.Erdos1011PriceN41FreshS8L7Range94

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_2 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 97) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 79
  · exact erdos1011PriceN41FreshS8L7Range75 (by omega) hJ hsub
  ·
    by_cases h : R < 84
    · exact erdos1011PriceN41FreshS8L7Range79 (by omega) hJ hsub
    ·
      by_cases h : R < 87
      · exact erdos1011PriceN41FreshS8L7Range84 (by omega) hJ hsub
      ·
        by_cases h : R < 91
        · exact erdos1011PriceN41FreshS8L7Range87 (by omega) hJ hsub
        ·
          by_cases h : R < 94
          · exact erdos1011PriceN41FreshS8L7Range91 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range94 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_2

end ProofLab.Erdos1011N41
