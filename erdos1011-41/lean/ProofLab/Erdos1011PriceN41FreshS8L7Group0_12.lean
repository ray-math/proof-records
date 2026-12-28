import ProofLab.Erdos1011PriceN41FreshS8L7Range223
import ProofLab.Erdos1011PriceN41FreshS8L7Range224
import ProofLab.Erdos1011PriceN41FreshS8L7Range228
import ProofLab.Erdos1011PriceN41FreshS8L7Range230
import ProofLab.Erdos1011PriceN41FreshS8L7Range231
import ProofLab.Erdos1011PriceN41FreshS8L7Range233

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_12 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 234) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 224
  · exact erdos1011PriceN41FreshS8L7Range223 (by omega) hJ hsub
  ·
    by_cases h : R < 228
    · exact erdos1011PriceN41FreshS8L7Range224 (by omega) hJ hsub
    ·
      by_cases h : R < 230
      · exact erdos1011PriceN41FreshS8L7Range228 (by omega) hJ hsub
      ·
        by_cases h : R < 231
        · exact erdos1011PriceN41FreshS8L7Range230 (by omega) hJ hsub
        ·
          by_cases h : R < 233
          · exact erdos1011PriceN41FreshS8L7Range231 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range233 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_12

end ProofLab.Erdos1011N41
