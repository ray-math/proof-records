import ProofLab.Erdos1011PriceN41FreshS8L5Range75
import ProofLab.Erdos1011PriceN41FreshS8L5Range79
import ProofLab.Erdos1011PriceN41FreshS8L5Range84
import ProofLab.Erdos1011PriceN41FreshS8L5Range87
import ProofLab.Erdos1011PriceN41FreshS8L5Range91
import ProofLab.Erdos1011PriceN41FreshS8L5Range94

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_2 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 97) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 79
  · exact erdos1011PriceN41FreshS8L5Range75 (by omega) hJ hsub
  ·
    by_cases h : R < 84
    · exact erdos1011PriceN41FreshS8L5Range79 (by omega) hJ hsub
    ·
      by_cases h : R < 87
      · exact erdos1011PriceN41FreshS8L5Range84 (by omega) hJ hsub
      ·
        by_cases h : R < 91
        · exact erdos1011PriceN41FreshS8L5Range87 (by omega) hJ hsub
        ·
          by_cases h : R < 94
          · exact erdos1011PriceN41FreshS8L5Range91 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range94 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_2

end ProofLab.Erdos1011N41
