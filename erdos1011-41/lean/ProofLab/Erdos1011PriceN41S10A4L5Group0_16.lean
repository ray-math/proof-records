import ProofLab.Erdos1011PriceN41S10A4L5Range382
import ProofLab.Erdos1011PriceN41S10A4L5Range383
import ProofLab.Erdos1011PriceN41S10A4L5Range384
import ProofLab.Erdos1011PriceN41S10A4L5Range392
import ProofLab.Erdos1011PriceN41S10A4L5Range397
import ProofLab.Erdos1011PriceN41S10A4L5Range401

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_16 {R J : Nat}
    (hR : 382 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 383
  · exact erdos1011PriceN41S10A4L5Range382 (by omega) hJ hsub
  ·
    by_cases h : R < 384
    · exact erdos1011PriceN41S10A4L5Range383 (by omega) hJ hsub
    ·
      by_cases h : R < 392
      · exact erdos1011PriceN41S10A4L5Range384 (by omega) hJ hsub
      ·
        by_cases h : R < 397
        · exact erdos1011PriceN41S10A4L5Range392 (by omega) hJ hsub
        ·
          by_cases h : R < 401
          · exact erdos1011PriceN41S10A4L5Range397 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range401 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_16

end ProofLab.Erdos1011N41
