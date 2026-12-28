import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange871
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange872
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange873
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange874
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange875
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange876

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_57 {R J : Nat}
    (hR : 871 ≤ R ∧ R < 877) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 872
  · exact erdos1011PriceN41S10A7L5EdgeRange871 (by omega) hJ hsub
  ·
    by_cases h : R < 873
    · exact erdos1011PriceN41S10A7L5EdgeRange872 (by omega) hJ hsub
    ·
      by_cases h : R < 874
      · exact erdos1011PriceN41S10A7L5EdgeRange873 (by omega) hJ hsub
      ·
        by_cases h : R < 875
        · exact erdos1011PriceN41S10A7L5EdgeRange874 (by omega) hJ hsub
        ·
          by_cases h : R < 876
          · exact erdos1011PriceN41S10A7L5EdgeRange875 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange876 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_57

end ProofLab.Erdos1011N41
