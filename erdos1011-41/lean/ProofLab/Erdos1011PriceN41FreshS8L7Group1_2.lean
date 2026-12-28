import ProofLab.Erdos1011PriceN41FreshS8L7Group0_12
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_13
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_14
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_15
import ProofLab.Erdos1011PriceN41FreshS8L7Group0_16

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group1_2 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 234
  · exact erdos1011PriceN41FreshS8L7Group0_12 (by omega) hJ hsub
  ·
    by_cases h : R < 240
    · exact erdos1011PriceN41FreshS8L7Group0_13 (by omega) hJ hsub
    ·
      by_cases h : R < 247
      · exact erdos1011PriceN41FreshS8L7Group0_14 (by omega) hJ hsub
      ·
        by_cases h : R < 254
        · exact erdos1011PriceN41FreshS8L7Group0_15 (by omega) hJ hsub
        ·
          exact erdos1011PriceN41FreshS8L7Group0_16 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group1_2

end ProofLab.Erdos1011N41
