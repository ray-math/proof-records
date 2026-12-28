import ProofLab.Erdos1011PriceN41FreshS8L5Group0_6
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_7
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_8
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_9
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_10
import ProofLab.Erdos1011PriceN41FreshS8L5Group0_11

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group1_1 {R J : Nat}
    (hR : 126 ≤ R ∧ R < 207) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 150
  · exact erdos1011PriceN41FreshS8L5Group0_6 (by omega) hJ hsub
  ·
    by_cases h : R < 169
    · exact erdos1011PriceN41FreshS8L5Group0_7 (by omega) hJ hsub
    ·
      by_cases h : R < 179
      · exact erdos1011PriceN41FreshS8L5Group0_8 (by omega) hJ hsub
      ·
        by_cases h : R < 187
        · exact erdos1011PriceN41FreshS8L5Group0_9 (by omega) hJ hsub
        ·
          by_cases h : R < 197
          · exact erdos1011PriceN41FreshS8L5Group0_10 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Group0_11 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group1_1

end ProofLab.Erdos1011N41
