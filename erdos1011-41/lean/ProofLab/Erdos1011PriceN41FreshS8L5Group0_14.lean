import ProofLab.Erdos1011PriceN41FreshS8L5Range223
import ProofLab.Erdos1011PriceN41FreshS8L5Range224
import ProofLab.Erdos1011PriceN41FreshS8L5Range227
import ProofLab.Erdos1011PriceN41FreshS8L5Range229
import ProofLab.Erdos1011PriceN41FreshS8L5Range230
import ProofLab.Erdos1011PriceN41FreshS8L5Range231

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_14 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 232) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 224
  · exact erdos1011PriceN41FreshS8L5Range223 (by omega) hJ hsub
  ·
    by_cases h : R < 227
    · exact erdos1011PriceN41FreshS8L5Range224 (by omega) hJ hsub
    ·
      by_cases h : R < 229
      · exact erdos1011PriceN41FreshS8L5Range227 (by omega) hJ hsub
      ·
        by_cases h : R < 230
        · exact erdos1011PriceN41FreshS8L5Range229 (by omega) hJ hsub
        ·
          by_cases h : R < 231
          · exact erdos1011PriceN41FreshS8L5Range230 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range231 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_14

end ProofLab.Erdos1011N41
