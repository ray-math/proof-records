import ProofLab.Erdos1011PriceN41FreshS8L5Group0_12
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_13
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_14
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_15
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_16
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_17

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group1_2 {R J : Nat}
    (hR : 207 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 216
  · exact erdos1011PriceN41FreshS8L5Group0_12 (by omega) hJ hsub
  ·
    by_cases h : R < 223
    · exact erdos1011PriceN41FreshS8L5Group0_13 (by omega) hJ hsub
    ·
      by_cases h : R < 232
      · exact erdos1011PriceN41FreshS8L5Group0_14 (by omega) hJ hsub
      ·
        by_cases h : R < 238
        · exact erdos1011PriceN41FreshS8L5Group0_15 (by omega) hJ hsub
        ·
          by_cases h : R < 245
          · exact erdos1011PriceN41FreshS8L5Group0_16 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Group0_17 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group1_2

end ProofLab.Erdos1011N41
