import ProofLab.Erdos1011PriceN41FreshS8L7Range119
import ProofLab.Erdos1011PriceN41FreshS8L7Range122
import ProofLab.Erdos1011PriceN41FreshS8L7Range124
import ProofLab.Erdos1011PriceN41FreshS8L7Range126
import ProofLab.Erdos1011PriceN41FreshS8L7Range127
import ProofLab.Erdos1011PriceN41FreshS8L7Range132

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_4 {R J : Nat}
    (hR : 119 ≤ R ∧ R < 138) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 122
  · exact erdos1011PriceN41FreshS8L7Range119 (by omega) hJ hsub
  ·
    by_cases h : R < 124
    · exact erdos1011PriceN41FreshS8L7Range122 (by omega) hJ hsub
    ·
      by_cases h : R < 126
      · exact erdos1011PriceN41FreshS8L7Range124 (by omega) hJ hsub
      ·
        by_cases h : R < 127
        · exact erdos1011PriceN41FreshS8L7Range126 (by omega) hJ hsub
        ·
          by_cases h : R < 132
          · exact erdos1011PriceN41FreshS8L7Range127 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range132 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_4

end ProofLab.Erdos1011N41
