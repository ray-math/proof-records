import ProofLab.Erdos1011PriceN41S10A5L5Range994
import ProofLab.Erdos1011PriceN41S10A5L5Range995
import ProofLab.Erdos1011PriceN41S10A5L5Range996
import ProofLab.Erdos1011PriceN41S10A5L5Range997
import ProofLab.Erdos1011PriceN41S10A5L5Range998
import ProofLab.Erdos1011PriceN41S10A5L5Range999

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_74 {R J : Nat}
    (hR : 994 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 995
  · exact erdos1011PriceN41S10A5L5Range994 (by omega) hJ hsub
  ·
    by_cases h : R < 996
    · exact erdos1011PriceN41S10A5L5Range995 (by omega) hJ hsub
    ·
      by_cases h : R < 997
      · exact erdos1011PriceN41S10A5L5Range996 (by omega) hJ hsub
      ·
        by_cases h : R < 998
        · exact erdos1011PriceN41S10A5L5Range997 (by omega) hJ hsub
        ·
          by_cases h : R < 999
          · exact erdos1011PriceN41S10A5L5Range998 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range999 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_74

end ProofLab.Erdos1011N41
