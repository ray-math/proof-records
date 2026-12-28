import ProofLab.Erdos1011PriceN41FreshS8L7Range234
import ProofLab.Erdos1011PriceN41FreshS8L7Range235
import ProofLab.Erdos1011PriceN41FreshS8L7Range236
import ProofLab.Erdos1011PriceN41FreshS8L7Range237
import ProofLab.Erdos1011PriceN41FreshS8L7Range238
import ProofLab.Erdos1011PriceN41FreshS8L7Range239

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_13 {R J : Nat}
    (hR : 234 ≤ R ∧ R < 240) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 235
  · exact erdos1011PriceN41FreshS8L7Range234 (by omega) hJ hsub
  ·
    by_cases h : R < 236
    · exact erdos1011PriceN41FreshS8L7Range235 (by omega) hJ hsub
    ·
      by_cases h : R < 237
      · exact erdos1011PriceN41FreshS8L7Range236 (by omega) hJ hsub
      ·
        by_cases h : R < 238
        · exact erdos1011PriceN41FreshS8L7Range237 (by omega) hJ hsub
        ·
          by_cases h : R < 239
          · exact erdos1011PriceN41FreshS8L7Range238 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range239 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_13

end ProofLab.Erdos1011N41
