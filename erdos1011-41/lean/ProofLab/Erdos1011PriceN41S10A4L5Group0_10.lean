import ProofLab.Erdos1011PriceN41S10A4L5Range279
import ProofLab.Erdos1011PriceN41S10A4L5Range286
import ProofLab.Erdos1011PriceN41S10A4L5Range293
import ProofLab.Erdos1011PriceN41S10A4L5Range298
import ProofLab.Erdos1011PriceN41S10A4L5Range302
import ProofLab.Erdos1011PriceN41S10A4L5Range306

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_10 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 286
  · exact erdos1011PriceN41S10A4L5Range279 (by omega) hJ hsub
  ·
    by_cases h : R < 293
    · exact erdos1011PriceN41S10A4L5Range286 (by omega) hJ hsub
    ·
      by_cases h : R < 298
      · exact erdos1011PriceN41S10A4L5Range293 (by omega) hJ hsub
      ·
        by_cases h : R < 302
        · exact erdos1011PriceN41S10A4L5Range298 (by omega) hJ hsub
        ·
          by_cases h : R < 306
          · exact erdos1011PriceN41S10A4L5Range302 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range306 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_10

end ProofLab.Erdos1011N41
