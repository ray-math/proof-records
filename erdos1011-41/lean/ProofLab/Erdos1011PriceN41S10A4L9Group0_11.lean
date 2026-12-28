import ProofLab.Erdos1011PriceN41S10A4L9Range371
import ProofLab.Erdos1011PriceN41S10A4L9Range374
import ProofLab.Erdos1011PriceN41S10A4L9Range376
import ProofLab.Erdos1011PriceN41S10A4L9Range379
import ProofLab.Erdos1011PriceN41S10A4L9Range381
import ProofLab.Erdos1011PriceN41S10A4L9Range383

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_11 {R J : Nat}
    (hR : 371 ≤ R ∧ R < 389) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 374
  · exact erdos1011PriceN41S10A4L9Range371 (by omega) hJ hsub
  ·
    by_cases h : R < 376
    · exact erdos1011PriceN41S10A4L9Range374 (by omega) hJ hsub
    ·
      by_cases h : R < 379
      · exact erdos1011PriceN41S10A4L9Range376 (by omega) hJ hsub
      ·
        by_cases h : R < 381
        · exact erdos1011PriceN41S10A4L9Range379 (by omega) hJ hsub
        ·
          by_cases h : R < 383
          · exact erdos1011PriceN41S10A4L9Range381 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range383 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_11

end ProofLab.Erdos1011N41
