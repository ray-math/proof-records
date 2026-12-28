import ProofLab.Erdos1011PriceN41S10A5L7Range459
import ProofLab.Erdos1011PriceN41S10A5L7Range461
import ProofLab.Erdos1011PriceN41S10A5L7Range463
import ProofLab.Erdos1011PriceN41S10A5L7Range465
import ProofLab.Erdos1011PriceN41S10A5L7Range467
import ProofLab.Erdos1011PriceN41S10A5L7Range469

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_18 {R J : Nat}
    (hR : 459 ≤ R ∧ R < 470) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 461
  · exact erdos1011PriceN41S10A5L7Range459 (by omega) hJ hsub
  ·
    by_cases h : R < 463
    · exact erdos1011PriceN41S10A5L7Range461 (by omega) hJ hsub
    ·
      by_cases h : R < 465
      · exact erdos1011PriceN41S10A5L7Range463 (by omega) hJ hsub
      ·
        by_cases h : R < 467
        · exact erdos1011PriceN41S10A5L7Range465 (by omega) hJ hsub
        ·
          by_cases h : R < 469
          · exact erdos1011PriceN41S10A5L7Range467 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range469 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_18

end ProofLab.Erdos1011N41
