import ProofLab.Erdos1011PriceN41S10A5L7Range437
import ProofLab.Erdos1011PriceN41S10A5L7Range438
import ProofLab.Erdos1011PriceN41S10A5L7Range439
import ProofLab.Erdos1011PriceN41S10A5L7Range441
import ProofLab.Erdos1011PriceN41S10A5L7Range443
import ProofLab.Erdos1011PriceN41S10A5L7Range444

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_16 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 445) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 438
  · exact erdos1011PriceN41S10A5L7Range437 (by omega) hJ hsub
  ·
    by_cases h : R < 439
    · exact erdos1011PriceN41S10A5L7Range438 (by omega) hJ hsub
    ·
      by_cases h : R < 441
      · exact erdos1011PriceN41S10A5L7Range439 (by omega) hJ hsub
      ·
        by_cases h : R < 443
        · exact erdos1011PriceN41S10A5L7Range441 (by omega) hJ hsub
        ·
          by_cases h : R < 444
          · exact erdos1011PriceN41S10A5L7Range443 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range444 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_16

end ProofLab.Erdos1011N41
