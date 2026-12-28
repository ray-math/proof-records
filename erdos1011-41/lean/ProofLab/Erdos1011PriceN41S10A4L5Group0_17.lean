import ProofLab.Erdos1011PriceN41S10A4L5Range405
import ProofLab.Erdos1011PriceN41S10A4L5Range408
import ProofLab.Erdos1011PriceN41S10A4L5Range411
import ProofLab.Erdos1011PriceN41S10A4L5Range413
import ProofLab.Erdos1011PriceN41S10A4L5Range415
import ProofLab.Erdos1011PriceN41S10A4L5Range419

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_17 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 422) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 408
  · exact erdos1011PriceN41S10A4L5Range405 (by omega) hJ hsub
  ·
    by_cases h : R < 411
    · exact erdos1011PriceN41S10A4L5Range408 (by omega) hJ hsub
    ·
      by_cases h : R < 413
      · exact erdos1011PriceN41S10A4L5Range411 (by omega) hJ hsub
      ·
        by_cases h : R < 415
        · exact erdos1011PriceN41S10A4L5Range413 (by omega) hJ hsub
        ·
          by_cases h : R < 419
          · exact erdos1011PriceN41S10A4L5Range415 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range419 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_17

end ProofLab.Erdos1011N41
