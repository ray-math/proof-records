import ProofLab.Erdos1011PriceN41S10A4L9Range389
import ProofLab.Erdos1011PriceN41S10A4L9Range397
import ProofLab.Erdos1011PriceN41S10A4L9Range403
import ProofLab.Erdos1011PriceN41S10A4L9Range407
import ProofLab.Erdos1011PriceN41S10A4L9Range411
import ProofLab.Erdos1011PriceN41S10A4L9Range414

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_12 {R J : Nat}
    (hR : 389 ≤ R ∧ R < 418) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 397
  · exact erdos1011PriceN41S10A4L9Range389 (by omega) hJ hsub
  ·
    by_cases h : R < 403
    · exact erdos1011PriceN41S10A4L9Range397 (by omega) hJ hsub
    ·
      by_cases h : R < 407
      · exact erdos1011PriceN41S10A4L9Range403 (by omega) hJ hsub
      ·
        by_cases h : R < 411
        · exact erdos1011PriceN41S10A4L9Range407 (by omega) hJ hsub
        ·
          by_cases h : R < 414
          · exact erdos1011PriceN41S10A4L9Range411 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range414 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_12

end ProofLab.Erdos1011N41
