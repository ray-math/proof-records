import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange715
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange717
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange718
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange719
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange721
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange723

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_41 {R J : Nat}
    (hR : 715 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 717
  · exact erdos1011PriceN41S10A7L5EdgeRange715 (by omega) hJ hsub
  ·
    by_cases h : R < 718
    · exact erdos1011PriceN41S10A7L5EdgeRange717 (by omega) hJ hsub
    ·
      by_cases h : R < 719
      · exact erdos1011PriceN41S10A7L5EdgeRange718 (by omega) hJ hsub
      ·
        by_cases h : R < 721
        · exact erdos1011PriceN41S10A7L5EdgeRange719 (by omega) hJ hsub
        ·
          by_cases h : R < 723
          · exact erdos1011PriceN41S10A7L5EdgeRange721 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange723 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_41

end ProofLab.Erdos1011N41
