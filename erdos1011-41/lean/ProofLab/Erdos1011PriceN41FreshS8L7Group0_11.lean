import ProofLab.Erdos1011PriceN41FreshS8L7Range216
import ProofLab.Erdos1011PriceN41FreshS8L7Range218
import ProofLab.Erdos1011PriceN41FreshS8L7Range219
import ProofLab.Erdos1011PriceN41FreshS8L7Range220
import ProofLab.Erdos1011PriceN41FreshS8L7Range221
import ProofLab.Erdos1011PriceN41FreshS8L7Range222

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_11 {R J : Nat}
    (hR : 216 ≤ R ∧ R < 223) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 218
  · exact erdos1011PriceN41FreshS8L7Range216 (by omega) hJ hsub
  ·
    by_cases h : R < 219
    · exact erdos1011PriceN41FreshS8L7Range218 (by omega) hJ hsub
    ·
      by_cases h : R < 220
      · exact erdos1011PriceN41FreshS8L7Range219 (by omega) hJ hsub
      ·
        by_cases h : R < 221
        · exact erdos1011PriceN41FreshS8L7Range220 (by omega) hJ hsub
        ·
          by_cases h : R < 222
          · exact erdos1011PriceN41FreshS8L7Range221 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range222 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_11

end ProofLab.Erdos1011N41
