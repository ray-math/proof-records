import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange427
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange429
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange430
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange431
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange433
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange435

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_15 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 429
  · exact erdos1011PriceN41S10A6L7EdgeRange427 (by omega) hJ hsub
  ·
    by_cases h : R < 430
    · exact erdos1011PriceN41S10A6L7EdgeRange429 (by omega) hJ hsub
    ·
      by_cases h : R < 431
      · exact erdos1011PriceN41S10A6L7EdgeRange430 (by omega) hJ hsub
      ·
        by_cases h : R < 433
        · exact erdos1011PriceN41S10A6L7EdgeRange431 (by omega) hJ hsub
        ·
          by_cases h : R < 435
          · exact erdos1011PriceN41S10A6L7EdgeRange433 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange435 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_15

end ProofLab.Erdos1011N41
