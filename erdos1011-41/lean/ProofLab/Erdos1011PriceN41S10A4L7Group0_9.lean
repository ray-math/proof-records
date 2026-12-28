import ProofLab.Erdos1011PriceN41S10A4L7Range314
import ProofLab.Erdos1011PriceN41S10A4L7Range317
import ProofLab.Erdos1011PriceN41S10A4L7Range319
import ProofLab.Erdos1011PriceN41S10A4L7Range325
import ProofLab.Erdos1011PriceN41S10A4L7Range331
import ProofLab.Erdos1011PriceN41S10A4L7Range335

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_9 {R J : Nat}
    (hR : 314 ≤ R ∧ R < 340) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 317
  · exact erdos1011PriceN41S10A4L7Range314 (by omega) hJ hsub
  ·
    by_cases h : R < 319
    · exact erdos1011PriceN41S10A4L7Range317 (by omega) hJ hsub
    ·
      by_cases h : R < 325
      · exact erdos1011PriceN41S10A4L7Range319 (by omega) hJ hsub
      ·
        by_cases h : R < 331
        · exact erdos1011PriceN41S10A4L7Range325 (by omega) hJ hsub
        ·
          by_cases h : R < 335
          · exact erdos1011PriceN41S10A4L7Range331 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range335 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_9

end ProofLab.Erdos1011N41
