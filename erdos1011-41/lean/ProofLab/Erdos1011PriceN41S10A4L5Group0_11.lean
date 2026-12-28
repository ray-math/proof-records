import ProofLab.Erdos1011PriceN41S10A4L5Range310
import ProofLab.Erdos1011PriceN41S10A4L5Range313
import ProofLab.Erdos1011PriceN41S10A4L5Range316
import ProofLab.Erdos1011PriceN41S10A4L5Range318
import ProofLab.Erdos1011PriceN41S10A4L5Range321
import ProofLab.Erdos1011PriceN41S10A4L5Range328

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_11 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 333) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 313
  · exact erdos1011PriceN41S10A4L5Range310 (by omega) hJ hsub
  ·
    by_cases h : R < 316
    · exact erdos1011PriceN41S10A4L5Range313 (by omega) hJ hsub
    ·
      by_cases h : R < 318
      · exact erdos1011PriceN41S10A4L5Range316 (by omega) hJ hsub
      ·
        by_cases h : R < 321
        · exact erdos1011PriceN41S10A4L5Range318 (by omega) hJ hsub
        ·
          by_cases h : R < 328
          · exact erdos1011PriceN41S10A4L5Range321 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range328 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_11

end ProofLab.Erdos1011N41
