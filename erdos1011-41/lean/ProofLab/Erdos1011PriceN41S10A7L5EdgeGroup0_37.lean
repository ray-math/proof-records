import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange671
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange675
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange678
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange681
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange683
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange685

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_37 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 686) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 675
  · exact erdos1011PriceN41S10A7L5EdgeRange671 (by omega) hJ hsub
  ·
    by_cases h : R < 678
    · exact erdos1011PriceN41S10A7L5EdgeRange675 (by omega) hJ hsub
    ·
      by_cases h : R < 681
      · exact erdos1011PriceN41S10A7L5EdgeRange678 (by omega) hJ hsub
      ·
        by_cases h : R < 683
        · exact erdos1011PriceN41S10A7L5EdgeRange681 (by omega) hJ hsub
        ·
          by_cases h : R < 685
          · exact erdos1011PriceN41S10A7L5EdgeRange683 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange685 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_37

end ProofLab.Erdos1011N41
