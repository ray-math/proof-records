import ProofLab.Erdos1011PriceN41S10A4L7Range393
import ProofLab.Erdos1011PriceN41S10A4L7Range397
import ProofLab.Erdos1011PriceN41S10A4L7Range401
import ProofLab.Erdos1011PriceN41S10A4L7Range405
import ProofLab.Erdos1011PriceN41S10A4L7Range407
import ProofLab.Erdos1011PriceN41S10A4L7Range410

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_13 {R J : Nat}
    (hR : 393 ≤ R ∧ R < 413) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 397
  · exact erdos1011PriceN41S10A4L7Range393 (by omega) hJ hsub
  ·
    by_cases h : R < 401
    · exact erdos1011PriceN41S10A4L7Range397 (by omega) hJ hsub
    ·
      by_cases h : R < 405
      · exact erdos1011PriceN41S10A4L7Range401 (by omega) hJ hsub
      ·
        by_cases h : R < 407
        · exact erdos1011PriceN41S10A4L7Range405 (by omega) hJ hsub
        ·
          by_cases h : R < 410
          · exact erdos1011PriceN41S10A4L7Range407 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range410 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_13

end ProofLab.Erdos1011N41
