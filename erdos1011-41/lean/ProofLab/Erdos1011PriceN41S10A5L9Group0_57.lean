import ProofLab.Erdos1011PriceN41S10A5L9Range997
import ProofLab.Erdos1011PriceN41S10A5L9Range998
import ProofLab.Erdos1011PriceN41S10A5L9Range999
import ProofLab.Erdos1011PriceN41S10A5L9Range1000
import ProofLab.Erdos1011PriceN41S10A5L9Range1001
import ProofLab.Erdos1011PriceN41S10A5L9Range1002

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_57 {R J : Nat}
    (hR : 997 ≤ R ∧ R < 1003) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 998
  · exact erdos1011PriceN41S10A5L9Range997 (by omega) hJ hsub
  ·
    by_cases h : R < 999
    · exact erdos1011PriceN41S10A5L9Range998 (by omega) hJ hsub
    ·
      by_cases h : R < 1000
      · exact erdos1011PriceN41S10A5L9Range999 (by omega) hJ hsub
      ·
        by_cases h : R < 1001
        · exact erdos1011PriceN41S10A5L9Range1000 (by omega) hJ hsub
        ·
          by_cases h : R < 1002
          · exact erdos1011PriceN41S10A5L9Range1001 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range1002 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_57

end ProofLab.Erdos1011N41
