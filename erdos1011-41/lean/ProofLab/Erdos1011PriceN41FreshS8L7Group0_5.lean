import ProofLab.Erdos1011PriceN41FreshS8L7Range138
import ProofLab.Erdos1011PriceN41FreshS8L7Range142
import ProofLab.Erdos1011PriceN41FreshS8L7Range146
import ProofLab.Erdos1011PriceN41FreshS8L7Range150
import ProofLab.Erdos1011PriceN41FreshS8L7Range153
import ProofLab.Erdos1011PriceN41FreshS8L7Range156

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_5 {R J : Nat}
    (hR : 138 ≤ R ∧ R < 158) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 142
  · exact erdos1011PriceN41FreshS8L7Range138 (by omega) hJ hsub
  ·
    by_cases h : R < 146
    · exact erdos1011PriceN41FreshS8L7Range142 (by omega) hJ hsub
    ·
      by_cases h : R < 150
      · exact erdos1011PriceN41FreshS8L7Range146 (by omega) hJ hsub
      ·
        by_cases h : R < 153
        · exact erdos1011PriceN41FreshS8L7Range150 (by omega) hJ hsub
        ·
          by_cases h : R < 156
          · exact erdos1011PriceN41FreshS8L7Range153 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range156 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_5

end ProofLab.Erdos1011N41
