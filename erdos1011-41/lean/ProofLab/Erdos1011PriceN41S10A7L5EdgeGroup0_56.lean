import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange862
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange863
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange864
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange867
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange869
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange870

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_56 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 871) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 863
  · exact erdos1011PriceN41S10A7L5EdgeRange862 (by omega) hJ hsub
  ·
    by_cases h : R < 864
    · exact erdos1011PriceN41S10A7L5EdgeRange863 (by omega) hJ hsub
    ·
      by_cases h : R < 867
      · exact erdos1011PriceN41S10A7L5EdgeRange864 (by omega) hJ hsub
      ·
        by_cases h : R < 869
        · exact erdos1011PriceN41S10A7L5EdgeRange867 (by omega) hJ hsub
        ·
          by_cases h : R < 870
          · exact erdos1011PriceN41S10A7L5EdgeRange869 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange870 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_56

end ProofLab.Erdos1011N41
