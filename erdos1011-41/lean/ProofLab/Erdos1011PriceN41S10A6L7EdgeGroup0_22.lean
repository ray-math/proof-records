import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange494
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange495
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange496
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange498
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange499
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange500

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_22 {R J : Nat}
    (hR : 494 ≤ R ∧ R < 501) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 495
  · exact erdos1011PriceN41S10A6L7EdgeRange494 (by omega) hJ hsub
  ·
    by_cases h : R < 496
    · exact erdos1011PriceN41S10A6L7EdgeRange495 (by omega) hJ hsub
    ·
      by_cases h : R < 498
      · exact erdos1011PriceN41S10A6L7EdgeRange496 (by omega) hJ hsub
      ·
        by_cases h : R < 499
        · exact erdos1011PriceN41S10A6L7EdgeRange498 (by omega) hJ hsub
        ·
          by_cases h : R < 500
          · exact erdos1011PriceN41S10A6L7EdgeRange499 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange500 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_22

end ProofLab.Erdos1011N41
