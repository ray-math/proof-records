import ProofLab.Erdos1011PriceN41FreshS8L7Range240
import ProofLab.Erdos1011PriceN41FreshS8L7Range242
import ProofLab.Erdos1011PriceN41FreshS8L7Range243
import ProofLab.Erdos1011PriceN41FreshS8L7Range244
import ProofLab.Erdos1011PriceN41FreshS8L7Range245
import ProofLab.Erdos1011PriceN41FreshS8L7Range246

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_14 {R J : Nat}
    (hR : 240 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 242
  · exact erdos1011PriceN41FreshS8L7Range240 (by omega) hJ hsub
  ·
    by_cases h : R < 243
    · exact erdos1011PriceN41FreshS8L7Range242 (by omega) hJ hsub
    ·
      by_cases h : R < 244
      · exact erdos1011PriceN41FreshS8L7Range243 (by omega) hJ hsub
      ·
        by_cases h : R < 245
        · exact erdos1011PriceN41FreshS8L7Range244 (by omega) hJ hsub
        ·
          by_cases h : R < 246
          · exact erdos1011PriceN41FreshS8L7Range245 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range246 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_14

end ProofLab.Erdos1011N41
