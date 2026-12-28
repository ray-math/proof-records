import ProofLab.Erdos1011PriceN41S10A5L7Range0
import ProofLab.Erdos1011PriceN41S10A5L7Range16
import ProofLab.Erdos1011PriceN41S10A5L7Range31
import ProofLab.Erdos1011PriceN41S10A5L7Range44
import ProofLab.Erdos1011PriceN41S10A5L7Range54
import ProofLab.Erdos1011PriceN41S10A5L7Range62

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 75) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 16
  · exact erdos1011PriceN41S10A5L7Range0 (by omega) hJ hsub
  ·
    by_cases h : R < 31
    · exact erdos1011PriceN41S10A5L7Range16 (by omega) hJ hsub
    ·
      by_cases h : R < 44
      · exact erdos1011PriceN41S10A5L7Range31 (by omega) hJ hsub
      ·
        by_cases h : R < 54
        · exact erdos1011PriceN41S10A5L7Range44 (by omega) hJ hsub
        ·
          by_cases h : R < 62
          · exact erdos1011PriceN41S10A5L7Range54 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range62 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_0

end ProofLab.Erdos1011N41
