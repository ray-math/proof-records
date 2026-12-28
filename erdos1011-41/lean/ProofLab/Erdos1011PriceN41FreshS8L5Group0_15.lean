import ProofLab.Erdos1011PriceN41FreshS8L5Range232
import ProofLab.Erdos1011PriceN41FreshS8L5Range233
import ProofLab.Erdos1011PriceN41FreshS8L5Range234
import ProofLab.Erdos1011PriceN41FreshS8L5Range235
import ProofLab.Erdos1011PriceN41FreshS8L5Range236
import ProofLab.Erdos1011PriceN41FreshS8L5Range237

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_15 {R J : Nat}
    (hR : 232 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 233
  · exact erdos1011PriceN41FreshS8L5Range232 (by omega) hJ hsub
  ·
    by_cases h : R < 234
    · exact erdos1011PriceN41FreshS8L5Range233 (by omega) hJ hsub
    ·
      by_cases h : R < 235
      · exact erdos1011PriceN41FreshS8L5Range234 (by omega) hJ hsub
      ·
        by_cases h : R < 236
        · exact erdos1011PriceN41FreshS8L5Range235 (by omega) hJ hsub
        ·
          by_cases h : R < 237
          · exact erdos1011PriceN41FreshS8L5Range236 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range237 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_15

end ProofLab.Erdos1011N41
