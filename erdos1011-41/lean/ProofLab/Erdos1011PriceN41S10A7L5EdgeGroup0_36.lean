import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange653
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange657
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange661
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange664
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange667
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange669

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_36 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 671) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 657
  · exact erdos1011PriceN41S10A7L5EdgeRange653 (by omega) hJ hsub
  ·
    by_cases h : R < 661
    · exact erdos1011PriceN41S10A7L5EdgeRange657 (by omega) hJ hsub
    ·
      by_cases h : R < 664
      · exact erdos1011PriceN41S10A7L5EdgeRange661 (by omega) hJ hsub
      ·
        by_cases h : R < 667
        · exact erdos1011PriceN41S10A7L5EdgeRange664 (by omega) hJ hsub
        ·
          by_cases h : R < 669
          · exact erdos1011PriceN41S10A7L5EdgeRange667 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange669 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_36

end ProofLab.Erdos1011N41
