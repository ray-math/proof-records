import ProofLab.Erdos1011PriceN41S10A5L9Range0
import ProofLab.Erdos1011PriceN41S10A5L9Range16
import ProofLab.Erdos1011PriceN41S10A5L9Range31
import ProofLab.Erdos1011PriceN41S10A5L9Range44
import ProofLab.Erdos1011PriceN41S10A5L9Range54
import ProofLab.Erdos1011PriceN41S10A5L9Range62

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 74) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 16
  · exact erdos1011PriceN41S10A5L9Range0 (by omega) hJ hsub
  ·
    by_cases h : R < 31
    · exact erdos1011PriceN41S10A5L9Range16 (by omega) hJ hsub
    ·
      by_cases h : R < 44
      · exact erdos1011PriceN41S10A5L9Range31 (by omega) hJ hsub
      ·
        by_cases h : R < 54
        · exact erdos1011PriceN41S10A5L9Range44 (by omega) hJ hsub
        ·
          by_cases h : R < 62
          · exact erdos1011PriceN41S10A5L9Range54 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range62 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_0

end ProofLab.Erdos1011N41
