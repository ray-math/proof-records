import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange953
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange954
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange955
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange956
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange957
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange958

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_61 {R J : Nat}
    (hR : 953 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 954
  · exact erdos1011PriceN41S10A6L7EdgeRange953 (by omega) hJ hsub
  ·
    by_cases h : R < 955
    · exact erdos1011PriceN41S10A6L7EdgeRange954 (by omega) hJ hsub
    ·
      by_cases h : R < 956
      · exact erdos1011PriceN41S10A6L7EdgeRange955 (by omega) hJ hsub
      ·
        by_cases h : R < 957
        · exact erdos1011PriceN41S10A6L7EdgeRange956 (by omega) hJ hsub
        ·
          by_cases h : R < 958
          · exact erdos1011PriceN41S10A6L7EdgeRange957 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange958 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_61

end ProofLab.Erdos1011N41
