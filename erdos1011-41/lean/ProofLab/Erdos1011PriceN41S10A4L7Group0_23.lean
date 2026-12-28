import ProofLab.Erdos1011PriceN41S10A4L7Range502
import ProofLab.Erdos1011PriceN41S10A4L7Range503
import ProofLab.Erdos1011PriceN41S10A4L7Range504
import ProofLab.Erdos1011PriceN41S10A4L7Range505
import ProofLab.Erdos1011PriceN41S10A4L7Range506
import ProofLab.Erdos1011PriceN41S10A4L7Range507

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_23 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 503
  · exact erdos1011PriceN41S10A4L7Range502 (by omega) hJ hsub
  ·
    by_cases h : R < 504
    · exact erdos1011PriceN41S10A4L7Range503 (by omega) hJ hsub
    ·
      by_cases h : R < 505
      · exact erdos1011PriceN41S10A4L7Range504 (by omega) hJ hsub
      ·
        by_cases h : R < 506
        · exact erdos1011PriceN41S10A4L7Range505 (by omega) hJ hsub
        ·
          by_cases h : R < 507
          · exact erdos1011PriceN41S10A4L7Range506 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range507 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_23

end ProofLab.Erdos1011N41
