import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange493
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange494
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange495
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange496
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange498
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange499

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_26 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 500) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 494
  · exact erdos1011PriceN41S10A7L5EdgeRange493 (by omega) hJ hsub
  ·
    by_cases h : R < 495
    · exact erdos1011PriceN41S10A7L5EdgeRange494 (by omega) hJ hsub
    ·
      by_cases h : R < 496
      · exact erdos1011PriceN41S10A7L5EdgeRange495 (by omega) hJ hsub
      ·
        by_cases h : R < 498
        · exact erdos1011PriceN41S10A7L5EdgeRange496 (by omega) hJ hsub
        ·
          by_cases h : R < 499
          · exact erdos1011PriceN41S10A7L5EdgeRange498 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange499 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_26

end ProofLab.Erdos1011N41
