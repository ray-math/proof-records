import ProofLab.Erdos1011PriceN41FreshS8L5Range179
import ProofLab.Erdos1011PriceN41FreshS8L5Range181
import ProofLab.Erdos1011PriceN41FreshS8L5Range182
import ProofLab.Erdos1011PriceN41FreshS8L5Range183
import ProofLab.Erdos1011PriceN41FreshS8L5Range184
import ProofLab.Erdos1011PriceN41FreshS8L5Range186

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_9 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 187) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 181
  · exact erdos1011PriceN41FreshS8L5Range179 (by omega) hJ hsub
  ·
    by_cases h : R < 182
    · exact erdos1011PriceN41FreshS8L5Range181 (by omega) hJ hsub
    ·
      by_cases h : R < 183
      · exact erdos1011PriceN41FreshS8L5Range182 (by omega) hJ hsub
      ·
        by_cases h : R < 184
        · exact erdos1011PriceN41FreshS8L5Range183 (by omega) hJ hsub
        ·
          by_cases h : R < 186
          · exact erdos1011PriceN41FreshS8L5Range184 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range186 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_9

end ProofLab.Erdos1011N41
