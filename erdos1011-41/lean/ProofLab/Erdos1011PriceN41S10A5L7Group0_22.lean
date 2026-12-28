import ProofLab.Erdos1011PriceN41S10A5L7Range494
import ProofLab.Erdos1011PriceN41S10A5L7Range495
import ProofLab.Erdos1011PriceN41S10A5L7Range496
import ProofLab.Erdos1011PriceN41S10A5L7Range498
import ProofLab.Erdos1011PriceN41S10A5L7Range499
import ProofLab.Erdos1011PriceN41S10A5L7Range500

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_22 {R J : Nat}
    (hR : 494 ≤ R ∧ R < 501) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 495
  · exact erdos1011PriceN41S10A5L7Range494 (by omega) hJ hsub
  ·
    by_cases h : R < 496
    · exact erdos1011PriceN41S10A5L7Range495 (by omega) hJ hsub
    ·
      by_cases h : R < 498
      · exact erdos1011PriceN41S10A5L7Range496 (by omega) hJ hsub
      ·
        by_cases h : R < 499
        · exact erdos1011PriceN41S10A5L7Range498 (by omega) hJ hsub
        ·
          by_cases h : R < 500
          · exact erdos1011PriceN41S10A5L7Range499 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range500 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_22

end ProofLab.Erdos1011N41
