import ProofLab.Erdos1011PriceN41FreshS8L5Group0_0
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_1
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_2
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_3
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_4
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_5

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group1_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 126) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 48
  · exact erdos1011PriceN41FreshS8L5Group0_0 (by omega) hJ hsub
  ·
    by_cases h : R < 75
    · exact erdos1011PriceN41FreshS8L5Group0_1 (by omega) hJ hsub
    ·
      by_cases h : R < 97
      · exact erdos1011PriceN41FreshS8L5Group0_2 (by omega) hJ hsub
      ·
        by_cases h : R < 110
        · exact erdos1011PriceN41FreshS8L5Group0_3 (by omega) hJ hsub
        ·
          by_cases h : R < 119
          · exact erdos1011PriceN41FreshS8L5Group0_4 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Group0_5 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group1_0

end ProofLab.Erdos1011N41
