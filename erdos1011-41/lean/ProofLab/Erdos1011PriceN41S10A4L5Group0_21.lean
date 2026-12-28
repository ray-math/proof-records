import ProofLab.Erdos1011PriceN41S10A4L5Range448
import ProofLab.Erdos1011PriceN41S10A4L5Range453
import ProofLab.Erdos1011PriceN41S10A4L5Range455
import ProofLab.Erdos1011PriceN41S10A4L5Range457
import ProofLab.Erdos1011PriceN41S10A4L5Range459
import ProofLab.Erdos1011PriceN41S10A4L5Range461

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_21 {R J : Nat}
    (hR : 448 ≤ R ∧ R < 462) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 453
  · exact erdos1011PriceN41S10A4L5Range448 (by omega) hJ hsub
  ·
    by_cases h : R < 455
    · exact erdos1011PriceN41S10A4L5Range453 (by omega) hJ hsub
    ·
      by_cases h : R < 457
      · exact erdos1011PriceN41S10A4L5Range455 (by omega) hJ hsub
      ·
        by_cases h : R < 459
        · exact erdos1011PriceN41S10A4L5Range457 (by omega) hJ hsub
        ·
          by_cases h : R < 461
          · exact erdos1011PriceN41S10A4L5Range459 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range461 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_21

end ProofLab.Erdos1011N41
