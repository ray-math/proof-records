import ProofLab.Erdos1011PriceN41FreshS8L5Range97
import ProofLab.Erdos1011PriceN41FreshS8L5Range101
import ProofLab.Erdos1011PriceN41FreshS8L5Range103
import ProofLab.Erdos1011PriceN41FreshS8L5Range105
import ProofLab.Erdos1011PriceN41FreshS8L5Range107
import ProofLab.Erdos1011PriceN41FreshS8L5Range109

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_3 {R J : Nat}
    (hR : 97 ≤ R ∧ R < 110) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 101
  · exact erdos1011PriceN41FreshS8L5Range97 (by omega) hJ hsub
  ·
    by_cases h : R < 103
    · exact erdos1011PriceN41FreshS8L5Range101 (by omega) hJ hsub
    ·
      by_cases h : R < 105
      · exact erdos1011PriceN41FreshS8L5Range103 (by omega) hJ hsub
      ·
        by_cases h : R < 107
        · exact erdos1011PriceN41FreshS8L5Range105 (by omega) hJ hsub
        ·
          by_cases h : R < 109
          · exact erdos1011PriceN41FreshS8L5Range107 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range109 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_3

end ProofLab.Erdos1011N41
