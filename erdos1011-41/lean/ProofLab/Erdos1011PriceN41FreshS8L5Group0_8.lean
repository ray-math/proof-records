import ProofLab.Erdos1011PriceN41FreshS8L5Range169
import ProofLab.Erdos1011PriceN41FreshS8L5Range171
import ProofLab.Erdos1011PriceN41FreshS8L5Range173
import ProofLab.Erdos1011PriceN41FreshS8L5Range174
import ProofLab.Erdos1011PriceN41FreshS8L5Range175
import ProofLab.Erdos1011PriceN41FreshS8L5Range177

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_8 {R J : Nat}
    (hR : 169 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 171
  · exact erdos1011PriceN41FreshS8L5Range169 (by omega) hJ hsub
  ·
    by_cases h : R < 173
    · exact erdos1011PriceN41FreshS8L5Range171 (by omega) hJ hsub
    ·
      by_cases h : R < 174
      · exact erdos1011PriceN41FreshS8L5Range173 (by omega) hJ hsub
      ·
        by_cases h : R < 175
        · exact erdos1011PriceN41FreshS8L5Range174 (by omega) hJ hsub
        ·
          by_cases h : R < 177
          · exact erdos1011PriceN41FreshS8L5Range175 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range177 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_8

end ProofLab.Erdos1011N41
