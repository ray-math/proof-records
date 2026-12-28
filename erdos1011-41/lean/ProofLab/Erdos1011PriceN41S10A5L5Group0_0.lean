import ProofLab.Erdos1011PriceN41S10A5L5Range0
import ProofLab.Erdos1011PriceN41S10A5L5Range16
import ProofLab.Erdos1011PriceN41S10A5L5Range32
import ProofLab.Erdos1011PriceN41S10A5L5Range46
import ProofLab.Erdos1011PriceN41S10A5L5Range55
import ProofLab.Erdos1011PriceN41S10A5L5Range62

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 73) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 16
  · exact erdos1011PriceN41S10A5L5Range0 (by omega) hJ hsub
  ·
    by_cases h : R < 32
    · exact erdos1011PriceN41S10A5L5Range16 (by omega) hJ hsub
    ·
      by_cases h : R < 46
      · exact erdos1011PriceN41S10A5L5Range32 (by omega) hJ hsub
      ·
        by_cases h : R < 55
        · exact erdos1011PriceN41S10A5L5Range46 (by omega) hJ hsub
        ·
          by_cases h : R < 62
          · exact erdos1011PriceN41S10A5L5Range55 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range62 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_0

end ProofLab.Erdos1011N41
