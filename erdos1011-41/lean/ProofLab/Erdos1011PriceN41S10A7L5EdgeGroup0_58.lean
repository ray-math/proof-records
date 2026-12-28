import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange877
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange878
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange879
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange880
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange882
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange883

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_58 {R J : Nat}
    (hR : 877 ≤ R ∧ R < 884) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 878
  · exact erdos1011PriceN41S10A7L5EdgeRange877 (by omega) hJ hsub
  ·
    by_cases h : R < 879
    · exact erdos1011PriceN41S10A7L5EdgeRange878 (by omega) hJ hsub
    ·
      by_cases h : R < 880
      · exact erdos1011PriceN41S10A7L5EdgeRange879 (by omega) hJ hsub
      ·
        by_cases h : R < 882
        · exact erdos1011PriceN41S10A7L5EdgeRange880 (by omega) hJ hsub
        ·
          by_cases h : R < 883
          · exact erdos1011PriceN41S10A7L5EdgeRange882 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange883 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_58

end ProofLab.Erdos1011N41
