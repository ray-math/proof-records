import ProofLab.Erdos1011PriceN41FreshS8L5Range245
import ProofLab.Erdos1011PriceN41FreshS8L5Range246
import ProofLab.Erdos1011PriceN41FreshS8L5Range247
import ProofLab.Erdos1011PriceN41FreshS8L5Range248
import ProofLab.Erdos1011PriceN41FreshS8L5Range249
import ProofLab.Erdos1011PriceN41FreshS8L5Range250

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_17 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 246
  · exact erdos1011PriceN41FreshS8L5Range245 (by omega) hJ hsub
  ·
    by_cases h : R < 247
    · exact erdos1011PriceN41FreshS8L5Range246 (by omega) hJ hsub
    ·
      by_cases h : R < 248
      · exact erdos1011PriceN41FreshS8L5Range247 (by omega) hJ hsub
      ·
        by_cases h : R < 249
        · exact erdos1011PriceN41FreshS8L5Range248 (by omega) hJ hsub
        ·
          by_cases h : R < 250
          · exact erdos1011PriceN41FreshS8L5Range249 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range250 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_17

end ProofLab.Erdos1011N41
