import ProofLab.Erdos1011PriceN41FreshS8L5Range238
import ProofLab.Erdos1011PriceN41FreshS8L5Range239
import ProofLab.Erdos1011PriceN41FreshS8L5Range240
import ProofLab.Erdos1011PriceN41FreshS8L5Range242
import ProofLab.Erdos1011PriceN41FreshS8L5Range243
import ProofLab.Erdos1011PriceN41FreshS8L5Range244

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_16 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 239
  · exact erdos1011PriceN41FreshS8L5Range238 (by omega) hJ hsub
  ·
    by_cases h : R < 240
    · exact erdos1011PriceN41FreshS8L5Range239 (by omega) hJ hsub
    ·
      by_cases h : R < 242
      · exact erdos1011PriceN41FreshS8L5Range240 (by omega) hJ hsub
      ·
        by_cases h : R < 243
        · exact erdos1011PriceN41FreshS8L5Range242 (by omega) hJ hsub
        ·
          by_cases h : R < 244
          · exact erdos1011PriceN41FreshS8L5Range243 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range244 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_16

end ProofLab.Erdos1011N41
