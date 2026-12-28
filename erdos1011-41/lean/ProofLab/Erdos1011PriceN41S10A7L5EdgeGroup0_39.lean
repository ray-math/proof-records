import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange695
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange696
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange698
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange699
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange700
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange701

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_39 {R J : Nat}
    (hR : 695 ≤ R ∧ R < 702) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 696
  · exact erdos1011PriceN41S10A7L5EdgeRange695 (by omega) hJ hsub
  ·
    by_cases h : R < 698
    · exact erdos1011PriceN41S10A7L5EdgeRange696 (by omega) hJ hsub
    ·
      by_cases h : R < 699
      · exact erdos1011PriceN41S10A7L5EdgeRange698 (by omega) hJ hsub
      ·
        by_cases h : R < 700
        · exact erdos1011PriceN41S10A7L5EdgeRange699 (by omega) hJ hsub
        ·
          by_cases h : R < 701
          · exact erdos1011PriceN41S10A7L5EdgeRange700 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange701 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_39

end ProofLab.Erdos1011N41
