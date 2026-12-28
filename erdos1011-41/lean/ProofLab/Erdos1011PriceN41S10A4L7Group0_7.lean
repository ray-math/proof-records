import ProofLab.Erdos1011PriceN41S10A4L7Range253
import ProofLab.Erdos1011PriceN41S10A4L7Range254
import ProofLab.Erdos1011PriceN41S10A4L7Range255
import ProofLab.Erdos1011PriceN41S10A4L7Range262
import ProofLab.Erdos1011PriceN41S10A4L7Range271
import ProofLab.Erdos1011PriceN41S10A4L7Range279

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_7 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 285) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 254
  · exact erdos1011PriceN41S10A4L7Range253 (by omega) hJ hsub
  ·
    by_cases h : R < 255
    · exact erdos1011PriceN41S10A4L7Range254 (by omega) hJ hsub
    ·
      by_cases h : R < 262
      · exact erdos1011PriceN41S10A4L7Range255 (by omega) hJ hsub
      ·
        by_cases h : R < 271
        · exact erdos1011PriceN41S10A4L7Range262 (by omega) hJ hsub
        ·
          by_cases h : R < 279
          · exact erdos1011PriceN41S10A4L7Range271 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range279 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_7

end ProofLab.Erdos1011N41
