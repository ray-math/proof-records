import ProofLab.Erdos1011PriceN41S10A4L5Range433
import ProofLab.Erdos1011PriceN41S10A4L5Range435
import ProofLab.Erdos1011PriceN41S10A4L5Range437
import ProofLab.Erdos1011PriceN41S10A4L5Range438
import ProofLab.Erdos1011PriceN41S10A4L5Range439
import ProofLab.Erdos1011PriceN41S10A4L5Range440

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_19 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 442) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 435
  · exact erdos1011PriceN41S10A4L5Range433 (by omega) hJ hsub
  ·
    by_cases h : R < 437
    · exact erdos1011PriceN41S10A4L5Range435 (by omega) hJ hsub
    ·
      by_cases h : R < 438
      · exact erdos1011PriceN41S10A4L5Range437 (by omega) hJ hsub
      ·
        by_cases h : R < 439
        · exact erdos1011PriceN41S10A4L5Range438 (by omega) hJ hsub
        ·
          by_cases h : R < 440
          · exact erdos1011PriceN41S10A4L5Range439 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range440 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_19

end ProofLab.Erdos1011N41
