import ProofLab.Erdos1011PriceN41FreshS8L5Range187
import ProofLab.Erdos1011PriceN41FreshS8L5Range188
import ProofLab.Erdos1011PriceN41FreshS8L5Range189
import ProofLab.Erdos1011PriceN41FreshS8L5Range190
import ProofLab.Erdos1011PriceN41FreshS8L5Range191
import ProofLab.Erdos1011PriceN41FreshS8L5Range192

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_10 {R J : Nat}
    (hR : 187 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 188
  · exact erdos1011PriceN41FreshS8L5Range187 (by omega) hJ hsub
  ·
    by_cases h : R < 189
    · exact erdos1011PriceN41FreshS8L5Range188 (by omega) hJ hsub
    ·
      by_cases h : R < 190
      · exact erdos1011PriceN41FreshS8L5Range189 (by omega) hJ hsub
      ·
        by_cases h : R < 191
        · exact erdos1011PriceN41FreshS8L5Range190 (by omega) hJ hsub
        ·
          by_cases h : R < 192
          · exact erdos1011PriceN41FreshS8L5Range191 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range192 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_10

end ProofLab.Erdos1011N41
