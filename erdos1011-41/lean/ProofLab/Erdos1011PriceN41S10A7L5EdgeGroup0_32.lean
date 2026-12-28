import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange603
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange605
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange607
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange611
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange614
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange617

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_32 {R J : Nat}
    (hR : 603 ≤ R ∧ R < 619) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 605
  · exact erdos1011PriceN41S10A7L5EdgeRange603 (by omega) hJ hsub
  ·
    by_cases h : R < 607
    · exact erdos1011PriceN41S10A7L5EdgeRange605 (by omega) hJ hsub
    ·
      by_cases h : R < 611
      · exact erdos1011PriceN41S10A7L5EdgeRange607 (by omega) hJ hsub
      ·
        by_cases h : R < 614
        · exact erdos1011PriceN41S10A7L5EdgeRange611 (by omega) hJ hsub
        ·
          by_cases h : R < 617
          · exact erdos1011PriceN41S10A7L5EdgeRange614 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange617 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_32

end ProofLab.Erdos1011N41
