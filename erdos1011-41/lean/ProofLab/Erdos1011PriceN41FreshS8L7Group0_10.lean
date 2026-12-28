import ProofLab.Erdos1011PriceN41FreshS8L7Range207
import ProofLab.Erdos1011PriceN41FreshS8L7Range209
import ProofLab.Erdos1011PriceN41FreshS8L7Range211
import ProofLab.Erdos1011PriceN41FreshS8L7Range213
import ProofLab.Erdos1011PriceN41FreshS8L7Range214
import ProofLab.Erdos1011PriceN41FreshS8L7Range215

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_10 {R J : Nat}
    (hR : 207 ≤ R ∧ R < 216) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 209
  · exact erdos1011PriceN41FreshS8L7Range207 (by omega) hJ hsub
  ·
    by_cases h : R < 211
    · exact erdos1011PriceN41FreshS8L7Range209 (by omega) hJ hsub
    ·
      by_cases h : R < 213
      · exact erdos1011PriceN41FreshS8L7Range211 (by omega) hJ hsub
      ·
        by_cases h : R < 214
        · exact erdos1011PriceN41FreshS8L7Range213 (by omega) hJ hsub
        ·
          by_cases h : R < 215
          · exact erdos1011PriceN41FreshS8L7Range214 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range215 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_10

end ProofLab.Erdos1011N41
