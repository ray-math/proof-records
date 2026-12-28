import ProofLab.Erdos1011PriceN41FreshS8L5Range197
import ProofLab.Erdos1011PriceN41FreshS8L5Range199
import ProofLab.Erdos1011PriceN41FreshS8L5Range201
import ProofLab.Erdos1011PriceN41FreshS8L5Range203
import ProofLab.Erdos1011PriceN41FreshS8L5Range205
import ProofLab.Erdos1011PriceN41FreshS8L5Range206

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_11 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 207) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 199
  · exact erdos1011PriceN41FreshS8L5Range197 (by omega) hJ hsub
  ·
    by_cases h : R < 201
    · exact erdos1011PriceN41FreshS8L5Range199 (by omega) hJ hsub
    ·
      by_cases h : R < 203
      · exact erdos1011PriceN41FreshS8L5Range201 (by omega) hJ hsub
      ·
        by_cases h : R < 205
        · exact erdos1011PriceN41FreshS8L5Range203 (by omega) hJ hsub
        ·
          by_cases h : R < 206
          · exact erdos1011PriceN41FreshS8L5Range205 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range206 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_11

end ProofLab.Erdos1011N41
