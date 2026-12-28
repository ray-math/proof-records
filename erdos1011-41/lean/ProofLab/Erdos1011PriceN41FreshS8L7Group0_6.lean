import ProofLab.Erdos1011PriceN41FreshS8L7Range158
import ProofLab.Erdos1011PriceN41FreshS8L7Range160
import ProofLab.Erdos1011PriceN41FreshS8L7Range165
import ProofLab.Erdos1011PriceN41FreshS8L7Range167
import ProofLab.Erdos1011PriceN41FreshS8L7Range169
import ProofLab.Erdos1011PriceN41FreshS8L7Range171

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_6 {R J : Nat}
    (hR : 158 ≤ R ∧ R < 173) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 160
  · exact erdos1011PriceN41FreshS8L7Range158 (by omega) hJ hsub
  ·
    by_cases h : R < 165
    · exact erdos1011PriceN41FreshS8L7Range160 (by omega) hJ hsub
    ·
      by_cases h : R < 167
      · exact erdos1011PriceN41FreshS8L7Range165 (by omega) hJ hsub
      ·
        by_cases h : R < 169
        · exact erdos1011PriceN41FreshS8L7Range167 (by omega) hJ hsub
        ·
          by_cases h : R < 171
          · exact erdos1011PriceN41FreshS8L7Range169 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range171 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_6

end ProofLab.Erdos1011N41
