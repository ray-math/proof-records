import ProofLab.Erdos1011PriceN41S10A4L7Range489
import ProofLab.Erdos1011PriceN41S10A4L7Range490
import ProofLab.Erdos1011PriceN41S10A4L7Range491
import ProofLab.Erdos1011PriceN41S10A4L7Range492
import ProofLab.Erdos1011PriceN41S10A4L7Range493
import ProofLab.Erdos1011PriceN41S10A4L7Range494

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_21 {R J : Nat}
    (hR : 489 ≤ R ∧ R < 495) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 490
  · exact erdos1011PriceN41S10A4L7Range489 (by omega) hJ hsub
  ·
    by_cases h : R < 491
    · exact erdos1011PriceN41S10A4L7Range490 (by omega) hJ hsub
    ·
      by_cases h : R < 492
      · exact erdos1011PriceN41S10A4L7Range491 (by omega) hJ hsub
      ·
        by_cases h : R < 493
        · exact erdos1011PriceN41S10A4L7Range492 (by omega) hJ hsub
        ·
          by_cases h : R < 494
          · exact erdos1011PriceN41S10A4L7Range493 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range494 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_21

end ProofLab.Erdos1011N41
