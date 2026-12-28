import ProofLab.Erdos1011PriceN41S10A4L5Range252
import ProofLab.Erdos1011PriceN41S10A4L5Range253
import ProofLab.Erdos1011PriceN41S10A4L5Range254
import ProofLab.Erdos1011PriceN41S10A4L5Range255
import ProofLab.Erdos1011PriceN41S10A4L5Range256
import ProofLab.Erdos1011PriceN41S10A4L5Range270

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_9 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 253
  · exact erdos1011PriceN41S10A4L5Range252 (by omega) hJ hsub
  ·
    by_cases h : R < 254
    · exact erdos1011PriceN41S10A4L5Range253 (by omega) hJ hsub
    ·
      by_cases h : R < 255
      · exact erdos1011PriceN41S10A4L5Range254 (by omega) hJ hsub
      ·
        by_cases h : R < 256
        · exact erdos1011PriceN41S10A4L5Range255 (by omega) hJ hsub
        ·
          by_cases h : R < 270
          · exact erdos1011PriceN41S10A4L5Range256 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range270 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_9

end ProofLab.Erdos1011N41
