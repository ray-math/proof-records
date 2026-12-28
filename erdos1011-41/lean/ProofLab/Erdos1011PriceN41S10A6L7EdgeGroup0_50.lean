import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange867
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange869
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange871
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange873
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange874
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange875

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_50 {R J : Nat}
    (hR : 867 ≤ R ∧ R < 876) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 869
  · exact erdos1011PriceN41S10A6L7EdgeRange867 (by omega) hJ hsub
  ·
    by_cases h : R < 871
    · exact erdos1011PriceN41S10A6L7EdgeRange869 (by omega) hJ hsub
    ·
      by_cases h : R < 873
      · exact erdos1011PriceN41S10A6L7EdgeRange871 (by omega) hJ hsub
      ·
        by_cases h : R < 874
        · exact erdos1011PriceN41S10A6L7EdgeRange873 (by omega) hJ hsub
        ·
          by_cases h : R < 875
          · exact erdos1011PriceN41S10A6L7EdgeRange874 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange875 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_50

end ProofLab.Erdos1011N41
