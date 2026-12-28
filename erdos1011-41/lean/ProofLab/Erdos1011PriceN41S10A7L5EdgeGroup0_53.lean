import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange832
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange837
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange839
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange841
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange843
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange845

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_53 {R J : Nat}
    (hR : 832 ≤ R ∧ R < 846) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 837
  · exact erdos1011PriceN41S10A7L5EdgeRange832 (by omega) hJ hsub
  ·
    by_cases h : R < 839
    · exact erdos1011PriceN41S10A7L5EdgeRange837 (by omega) hJ hsub
    ·
      by_cases h : R < 841
      · exact erdos1011PriceN41S10A7L5EdgeRange839 (by omega) hJ hsub
      ·
        by_cases h : R < 843
        · exact erdos1011PriceN41S10A7L5EdgeRange841 (by omega) hJ hsub
        ·
          by_cases h : R < 845
          · exact erdos1011PriceN41S10A7L5EdgeRange843 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange845 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_53

end ProofLab.Erdos1011N41
