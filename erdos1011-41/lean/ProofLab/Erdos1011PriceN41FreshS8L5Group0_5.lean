import ProofLab.Erdos1011PriceN41FreshS8L5Range119
import ProofLab.Erdos1011PriceN41FreshS8L5Range120
import ProofLab.Erdos1011PriceN41FreshS8L5Range122
import ProofLab.Erdos1011PriceN41FreshS8L5Range123
import ProofLab.Erdos1011PriceN41FreshS8L5Range124
import ProofLab.Erdos1011PriceN41FreshS8L5Range125

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_5 {R J : Nat}
    (hR : 119 ≤ R ∧ R < 126) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 120
  · exact erdos1011PriceN41FreshS8L5Range119 (by omega) hJ hsub
  ·
    by_cases h : R < 122
    · exact erdos1011PriceN41FreshS8L5Range120 (by omega) hJ hsub
    ·
      by_cases h : R < 123
      · exact erdos1011PriceN41FreshS8L5Range122 (by omega) hJ hsub
      ·
        by_cases h : R < 124
        · exact erdos1011PriceN41FreshS8L5Range123 (by omega) hJ hsub
        ·
          by_cases h : R < 125
          · exact erdos1011PriceN41FreshS8L5Range124 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range125 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_5

end ProofLab.Erdos1011N41
