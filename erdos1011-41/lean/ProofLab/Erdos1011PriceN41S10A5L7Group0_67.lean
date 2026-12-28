import ProofLab.Erdos1011PriceN41S10A5L7Range995
import ProofLab.Erdos1011PriceN41S10A5L7Range996
import ProofLab.Erdos1011PriceN41S10A5L7Range997
import ProofLab.Erdos1011PriceN41S10A5L7Range998
import ProofLab.Erdos1011PriceN41S10A5L7Range999
import ProofLab.Erdos1011PriceN41S10A5L7Range1000

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_67 {R J : Nat}
    (hR : 995 ≤ R ∧ R < 1001) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 996
  · exact erdos1011PriceN41S10A5L7Range995 (by omega) hJ hsub
  ·
    by_cases h : R < 997
    · exact erdos1011PriceN41S10A5L7Range996 (by omega) hJ hsub
    ·
      by_cases h : R < 998
      · exact erdos1011PriceN41S10A5L7Range997 (by omega) hJ hsub
      ·
        by_cases h : R < 999
        · exact erdos1011PriceN41S10A5L7Range998 (by omega) hJ hsub
        ·
          by_cases h : R < 1000
          · exact erdos1011PriceN41S10A5L7Range999 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range1000 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_67

end ProofLab.Erdos1011N41
