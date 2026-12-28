import ProofLab.Erdos1011PriceN41S10A4L9Range457
import ProofLab.Erdos1011PriceN41S10A4L9Range461
import ProofLab.Erdos1011PriceN41S10A4L9Range464
import ProofLab.Erdos1011PriceN41S10A4L9Range468
import ProofLab.Erdos1011PriceN41S10A4L9Range471
import ProofLab.Erdos1011PriceN41S10A4L9Range474

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_15 {R J : Nat}
    (hR : 457 ≤ R ∧ R < 476) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 461
  · exact erdos1011PriceN41S10A4L9Range457 (by omega) hJ hsub
  ·
    by_cases h : R < 464
    · exact erdos1011PriceN41S10A4L9Range461 (by omega) hJ hsub
    ·
      by_cases h : R < 468
      · exact erdos1011PriceN41S10A4L9Range464 (by omega) hJ hsub
      ·
        by_cases h : R < 471
        · exact erdos1011PriceN41S10A4L9Range468 (by omega) hJ hsub
        ·
          by_cases h : R < 474
          · exact erdos1011PriceN41S10A4L9Range471 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range474 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_15

end ProofLab.Erdos1011N41
