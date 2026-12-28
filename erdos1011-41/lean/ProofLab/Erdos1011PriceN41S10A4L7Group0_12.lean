import ProofLab.Erdos1011PriceN41S10A4L7Range377
import ProofLab.Erdos1011PriceN41S10A4L7Range379
import ProofLab.Erdos1011PriceN41S10A4L7Range381
import ProofLab.Erdos1011PriceN41S10A4L7Range382
import ProofLab.Erdos1011PriceN41S10A4L7Range383
import ProofLab.Erdos1011PriceN41S10A4L7Range387

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_12 {R J : Nat}
    (hR : 377 ≤ R ∧ R < 393) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 379
  · exact erdos1011PriceN41S10A4L7Range377 (by omega) hJ hsub
  ·
    by_cases h : R < 381
    · exact erdos1011PriceN41S10A4L7Range379 (by omega) hJ hsub
    ·
      by_cases h : R < 382
      · exact erdos1011PriceN41S10A4L7Range381 (by omega) hJ hsub
      ·
        by_cases h : R < 383
        · exact erdos1011PriceN41S10A4L7Range382 (by omega) hJ hsub
        ·
          by_cases h : R < 387
          · exact erdos1011PriceN41S10A4L7Range383 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range387 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_12

end ProofLab.Erdos1011N41
