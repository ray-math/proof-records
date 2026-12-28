import ProofLab.Erdos1011PriceN41FreshS8L5Range110
import ProofLab.Erdos1011PriceN41FreshS8L5Range111
import ProofLab.Erdos1011PriceN41FreshS8L5Range113
import ProofLab.Erdos1011PriceN41FreshS8L5Range115
import ProofLab.Erdos1011PriceN41FreshS8L5Range117
import ProofLab.Erdos1011PriceN41FreshS8L5Range118

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_4 {R J : Nat}
    (hR : 110 ≤ R ∧ R < 119) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 111
  · exact erdos1011PriceN41FreshS8L5Range110 (by omega) hJ hsub
  ·
    by_cases h : R < 113
    · exact erdos1011PriceN41FreshS8L5Range111 (by omega) hJ hsub
    ·
      by_cases h : R < 115
      · exact erdos1011PriceN41FreshS8L5Range113 (by omega) hJ hsub
      ·
        by_cases h : R < 117
        · exact erdos1011PriceN41FreshS8L5Range115 (by omega) hJ hsub
        ·
          by_cases h : R < 118
          · exact erdos1011PriceN41FreshS8L5Range117 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range118 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_4

end ProofLab.Erdos1011N41
