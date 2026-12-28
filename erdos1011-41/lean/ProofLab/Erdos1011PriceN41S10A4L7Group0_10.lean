import ProofLab.Erdos1011PriceN41S10A4L7Range340
import ProofLab.Erdos1011PriceN41S10A4L7Range343
import ProofLab.Erdos1011PriceN41S10A4L7Range346
import ProofLab.Erdos1011PriceN41S10A4L7Range349
import ProofLab.Erdos1011PriceN41S10A4L7Range351
import ProofLab.Erdos1011PriceN41S10A4L7Range355

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_10 {R J : Nat}
    (hR : 340 ≤ R ∧ R < 359) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 343
  · exact erdos1011PriceN41S10A4L7Range340 (by omega) hJ hsub
  ·
    by_cases h : R < 346
    · exact erdos1011PriceN41S10A4L7Range343 (by omega) hJ hsub
    ·
      by_cases h : R < 349
      · exact erdos1011PriceN41S10A4L7Range346 (by omega) hJ hsub
      ·
        by_cases h : R < 351
        · exact erdos1011PriceN41S10A4L7Range349 (by omega) hJ hsub
        ·
          by_cases h : R < 355
          · exact erdos1011PriceN41S10A4L7Range351 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range355 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_10

end ProofLab.Erdos1011N41
