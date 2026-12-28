import ProofLab.Erdos1011PriceN41FreshS8L7Range191
import ProofLab.Erdos1011PriceN41FreshS8L7Range192
import ProofLab.Erdos1011PriceN41FreshS8L7Range197
import ProofLab.Erdos1011PriceN41FreshS8L7Range200
import ProofLab.Erdos1011PriceN41FreshS8L7Range203
import ProofLab.Erdos1011PriceN41FreshS8L7Range205

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_9 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 207) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 192
  · exact erdos1011PriceN41FreshS8L7Range191 (by omega) hJ hsub
  ·
    by_cases h : R < 197
    · exact erdos1011PriceN41FreshS8L7Range192 (by omega) hJ hsub
    ·
      by_cases h : R < 200
      · exact erdos1011PriceN41FreshS8L7Range197 (by omega) hJ hsub
      ·
        by_cases h : R < 203
        · exact erdos1011PriceN41FreshS8L7Range200 (by omega) hJ hsub
        ·
          by_cases h : R < 205
          · exact erdos1011PriceN41FreshS8L7Range203 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range205 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_9

end ProofLab.Erdos1011N41
