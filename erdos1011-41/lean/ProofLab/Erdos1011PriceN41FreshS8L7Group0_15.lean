import ProofLab.Erdos1011PriceN41FreshS8L7Range247
import ProofLab.Erdos1011PriceN41FreshS8L7Range248
import ProofLab.Erdos1011PriceN41FreshS8L7Range250
import ProofLab.Erdos1011PriceN41FreshS8L7Range251
import ProofLab.Erdos1011PriceN41FreshS8L7Range252
import ProofLab.Erdos1011PriceN41FreshS8L7Range253

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_15 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 248
  · exact erdos1011PriceN41FreshS8L7Range247 (by omega) hJ hsub
  ·
    by_cases h : R < 250
    · exact erdos1011PriceN41FreshS8L7Range248 (by omega) hJ hsub
    ·
      by_cases h : R < 251
      · exact erdos1011PriceN41FreshS8L7Range250 (by omega) hJ hsub
      ·
        by_cases h : R < 252
        · exact erdos1011PriceN41FreshS8L7Range251 (by omega) hJ hsub
        ·
          by_cases h : R < 253
          · exact erdos1011PriceN41FreshS8L7Range252 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range253 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_15

end ProofLab.Erdos1011N41
