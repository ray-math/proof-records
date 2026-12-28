import ProofLab.Erdos1011PriceN41FreshS8L7Range46
import ProofLab.Erdos1011PriceN41FreshS8L7Range51
import ProofLab.Erdos1011PriceN41FreshS8L7Range55
import ProofLab.Erdos1011PriceN41FreshS8L7Range59
import ProofLab.Erdos1011PriceN41FreshS8L7Range62
import ProofLab.Erdos1011PriceN41FreshS8L7Range67

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7Group0_1 {R J : Nat}
    (hR : 46 ≤ R ∧ R < 75) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  by_cases h : R < 51
  · exact erdos1011PriceN41FreshS8L7Range46 (by omega) hJ hsub
  ·
    by_cases h : R < 55
    · exact erdos1011PriceN41FreshS8L7Range51 (by omega) hJ hsub
    ·
      by_cases h : R < 59
      · exact erdos1011PriceN41FreshS8L7Range55 (by omega) hJ hsub
      ·
        by_cases h : R < 62
        · exact erdos1011PriceN41FreshS8L7Range59 (by omega) hJ hsub
        ·
          by_cases h : R < 67
          · exact erdos1011PriceN41FreshS8L7Range62 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L7Range67 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L7Group0_1

end ProofLab.Erdos1011N41
