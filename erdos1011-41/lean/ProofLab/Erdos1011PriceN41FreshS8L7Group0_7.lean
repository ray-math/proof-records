import ProofLab.Erdos1011PriceN41FreshS8L7Range173
import ProofLab.Erdos1011PriceN41FreshS8L7Range174
import ProofLab.Erdos1011PriceN41FreshS8L7Range175
import ProofLab.Erdos1011PriceN41FreshS8L7Range177
import ProofLab.Erdos1011PriceN41FreshS8L7Range180
import ProofLab.Erdos1011PriceN41FreshS8L7Range182

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_7 {R J : Nat}
    (hR : 173 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 174
  · exact erdos1011PriceN41FreshS8L7Range173 (by omega) hJ hsub
  ·
    by_cases h : R < 175
    · exact erdos1011PriceN41FreshS8L7Range174 (by omega) hJ hsub
    ·
      by_cases h : R < 177
      · exact erdos1011PriceN41FreshS8L7Range175 (by omega) hJ hsub
      ·
        by_cases h : R < 180
        · exact erdos1011PriceN41FreshS8L7Range177 (by omega) hJ hsub
        ·
          by_cases h : R < 182
          · exact erdos1011PriceN41FreshS8L7Range180 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range182 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_7

end ProofLab.Erdos1011N41
