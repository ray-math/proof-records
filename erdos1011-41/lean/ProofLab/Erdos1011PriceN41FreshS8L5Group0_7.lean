import ProofLab.Erdos1011PriceN41FreshS8L5Range150
import ProofLab.Erdos1011PriceN41FreshS8L5Range154
import ProofLab.Erdos1011PriceN41FreshS8L5Range157
import ProofLab.Erdos1011PriceN41FreshS8L5Range159
import ProofLab.Erdos1011PriceN41FreshS8L5Range163
import ProofLab.Erdos1011PriceN41FreshS8L5Range166

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_7 {R J : Nat}
    (hR : 150 ≤ R ∧ R < 169) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 154
  · exact erdos1011PriceN41FreshS8L5Range150 (by omega) hJ hsub
  ·
    by_cases h : R < 157
    · exact erdos1011PriceN41FreshS8L5Range154 (by omega) hJ hsub
    ·
      by_cases h : R < 159
      · exact erdos1011PriceN41FreshS8L5Range157 (by omega) hJ hsub
      ·
        by_cases h : R < 163
        · exact erdos1011PriceN41FreshS8L5Range159 (by omega) hJ hsub
        ·
          by_cases h : R < 166
          · exact erdos1011PriceN41FreshS8L5Range163 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range166 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_7

end ProofLab.Erdos1011N41
