import ProofLab.Erdos1011PriceN41S10A5L7Range477
import ProofLab.Erdos1011PriceN41S10A5L7Range478
import ProofLab.Erdos1011PriceN41S10A5L7Range479
import ProofLab.Erdos1011PriceN41S10A5L7Range480
import ProofLab.Erdos1011PriceN41S10A5L7Range483
import ProofLab.Erdos1011PriceN41S10A5L7Range485

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_20 {R J : Nat}
    (hR : 477 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 478
  · exact erdos1011PriceN41S10A5L7Range477 (by omega) hJ hsub
  ·
    by_cases h : R < 479
    · exact erdos1011PriceN41S10A5L7Range478 (by omega) hJ hsub
    ·
      by_cases h : R < 480
      · exact erdos1011PriceN41S10A5L7Range479 (by omega) hJ hsub
      ·
        by_cases h : R < 483
        · exact erdos1011PriceN41S10A5L7Range480 (by omega) hJ hsub
        ·
          by_cases h : R < 485
          · exact erdos1011PriceN41S10A5L7Range483 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range485 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_20

end ProofLab.Erdos1011N41
