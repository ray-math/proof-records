import ProofLab.Erdos1011PriceN41S10A4L7Range446
import ProofLab.Erdos1011PriceN41S10A4L7Range447
import ProofLab.Erdos1011PriceN41S10A4L7Range448
import ProofLab.Erdos1011PriceN41S10A4L7Range453
import ProofLab.Erdos1011PriceN41S10A4L7Range456
import ProofLab.Erdos1011PriceN41S10A4L7Range459

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_17 {R J : Nat}
    (hR : 446 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 447
  · exact erdos1011PriceN41S10A4L7Range446 (by omega) hJ hsub
  ·
    by_cases h : R < 448
    · exact erdos1011PriceN41S10A4L7Range447 (by omega) hJ hsub
    ·
      by_cases h : R < 453
      · exact erdos1011PriceN41S10A4L7Range448 (by omega) hJ hsub
      ·
        by_cases h : R < 456
        · exact erdos1011PriceN41S10A4L7Range453 (by omega) hJ hsub
        ·
          by_cases h : R < 459
          · exact erdos1011PriceN41S10A4L7Range456 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range459 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_17

end ProofLab.Erdos1011N41
