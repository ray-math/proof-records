import ProofLab.Erdos1011PriceN41FreshS8L5Range48
import ProofLab.Erdos1011PriceN41FreshS8L5Range53
import ProofLab.Erdos1011PriceN41FreshS8L5Range56
import ProofLab.Erdos1011PriceN41FreshS8L5Range60
import ProofLab.Erdos1011PriceN41FreshS8L5Range63
import ProofLab.Erdos1011PriceN41FreshS8L5Range69

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_1 {R J : Nat}
    (hR : 48 ≤ R ∧ R < 75) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 53
  · exact erdos1011PriceN41FreshS8L5Range48 (by omega) hJ hsub
  ·
    by_cases h : R < 56
    · exact erdos1011PriceN41FreshS8L5Range53 (by omega) hJ hsub
    ·
      by_cases h : R < 60
      · exact erdos1011PriceN41FreshS8L5Range56 (by omega) hJ hsub
      ·
        by_cases h : R < 63
        · exact erdos1011PriceN41FreshS8L5Range60 (by omega) hJ hsub
        ·
          by_cases h : R < 69
          · exact erdos1011PriceN41FreshS8L5Range63 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range69 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_1

end ProofLab.Erdos1011N41
