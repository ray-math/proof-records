import ProofLab.Erdos1011PriceN41FreshS8L5Range126
import ProofLab.Erdos1011PriceN41FreshS8L5Range127
import ProofLab.Erdos1011PriceN41FreshS8L5Range128
import ProofLab.Erdos1011PriceN41FreshS8L5Range137
import ProofLab.Erdos1011PriceN41FreshS8L5Range141
import ProofLab.Erdos1011PriceN41FreshS8L5Range145

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_6 {R J : Nat}
    (hR : 126 ≤ R ∧ R < 150) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 127
  · exact erdos1011PriceN41FreshS8L5Range126 (by omega) hJ hsub
  ·
    by_cases h : R < 128
    · exact erdos1011PriceN41FreshS8L5Range127 (by omega) hJ hsub
    ·
      by_cases h : R < 137
      · exact erdos1011PriceN41FreshS8L5Range128 (by omega) hJ hsub
      ·
        by_cases h : R < 141
        · exact erdos1011PriceN41FreshS8L5Range137 (by omega) hJ hsub
        ·
          by_cases h : R < 145
          · exact erdos1011PriceN41FreshS8L5Range141 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range145 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_6

end ProofLab.Erdos1011N41
