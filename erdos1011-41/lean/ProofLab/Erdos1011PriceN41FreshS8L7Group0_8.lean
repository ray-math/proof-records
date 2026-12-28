import ProofLab.Erdos1011PriceN41FreshS8L7Range183
import ProofLab.Erdos1011PriceN41FreshS8L7Range185
import ProofLab.Erdos1011PriceN41FreshS8L7Range187
import ProofLab.Erdos1011PriceN41FreshS8L7Range188
import ProofLab.Erdos1011PriceN41FreshS8L7Range189
import ProofLab.Erdos1011PriceN41FreshS8L7Range190

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_8 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 185
  · exact erdos1011PriceN41FreshS8L7Range183 (by omega) hJ hsub
  ·
    by_cases h : R < 187
    · exact erdos1011PriceN41FreshS8L7Range185 (by omega) hJ hsub
    ·
      by_cases h : R < 188
      · exact erdos1011PriceN41FreshS8L7Range187 (by omega) hJ hsub
      ·
        by_cases h : R < 189
        · exact erdos1011PriceN41FreshS8L7Range188 (by omega) hJ hsub
        ·
          by_cases h : R < 190
          · exact erdos1011PriceN41FreshS8L7Range189 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range190 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_8

end ProofLab.Erdos1011N41
