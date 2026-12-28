import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange629
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange630
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange631
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange632
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange634
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange635

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_34 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 636) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 630
  · exact erdos1011PriceN41S10A7L5EdgeRange629 (by omega) hJ hsub
  ·
    by_cases h : R < 631
    · exact erdos1011PriceN41S10A7L5EdgeRange630 (by omega) hJ hsub
    ·
      by_cases h : R < 632
      · exact erdos1011PriceN41S10A7L5EdgeRange631 (by omega) hJ hsub
      ·
        by_cases h : R < 634
        · exact erdos1011PriceN41S10A7L5EdgeRange632 (by omega) hJ hsub
        ·
          by_cases h : R < 635
          · exact erdos1011PriceN41S10A7L5EdgeRange634 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange635 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_34

end ProofLab.Erdos1011N41
