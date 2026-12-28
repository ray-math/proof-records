import ProofLab.Erdos1011PriceN41FreshS8L7Group0_6
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_7
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_8
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_9
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_10
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_11

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group1_1 {R J : Nat}
    (hR : 158 ≤ R ∧ R < 223) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 173
  · exact erdos1011PriceN41FreshS8L7Group0_6 (by omega) hJ hsub
  ·
    by_cases h : R < 183
    · exact erdos1011PriceN41FreshS8L7Group0_7 (by omega) hJ hsub
    ·
      by_cases h : R < 191
      · exact erdos1011PriceN41FreshS8L7Group0_8 (by omega) hJ hsub
      ·
        by_cases h : R < 207
        · exact erdos1011PriceN41FreshS8L7Group0_9 (by omega) hJ hsub
        ·
          by_cases h : R < 216
          · exact erdos1011PriceN41FreshS8L7Group0_10 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Group0_11 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group1_1

end ProofLab.Erdos1011N41
