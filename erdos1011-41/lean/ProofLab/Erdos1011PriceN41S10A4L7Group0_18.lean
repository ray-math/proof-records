import ProofLab.Erdos1011PriceN41S10A4L7Range461
import ProofLab.Erdos1011PriceN41S10A4L7Range463
import ProofLab.Erdos1011PriceN41S10A4L7Range465
import ProofLab.Erdos1011PriceN41S10A4L7Range467
import ProofLab.Erdos1011PriceN41S10A4L7Range469
import ProofLab.Erdos1011PriceN41S10A4L7Range470

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_18 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 463
  · exact erdos1011PriceN41S10A4L7Range461 (by omega) hJ hsub
  ·
    by_cases h : R < 465
    · exact erdos1011PriceN41S10A4L7Range463 (by omega) hJ hsub
    ·
      by_cases h : R < 467
      · exact erdos1011PriceN41S10A4L7Range465 (by omega) hJ hsub
      ·
        by_cases h : R < 469
        · exact erdos1011PriceN41S10A4L7Range467 (by omega) hJ hsub
        ·
          by_cases h : R < 470
          · exact erdos1011PriceN41S10A4L7Range469 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range470 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_18

end ProofLab.Erdos1011N41
