import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange918
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange919
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange920
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange922
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange923
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange924

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_56 {R J : Nat}
    (hR : 918 ≤ R ∧ R < 925) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 919
  · exact erdos1011PriceN41S10A6L7EdgeRange918 (by omega) hJ hsub
  ·
    by_cases h : R < 920
    · exact erdos1011PriceN41S10A6L7EdgeRange919 (by omega) hJ hsub
    ·
      by_cases h : R < 922
      · exact erdos1011PriceN41S10A6L7EdgeRange920 (by omega) hJ hsub
      ·
        by_cases h : R < 923
        · exact erdos1011PriceN41S10A6L7EdgeRange922 (by omega) hJ hsub
        ·
          by_cases h : R < 924
          · exact erdos1011PriceN41S10A6L7EdgeRange923 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange924 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_56

end ProofLab.Erdos1011N41
