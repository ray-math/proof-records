import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange422
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange425
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange427
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange429
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange430
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange431

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_18 {R J : Nat}
    (hR : 422 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 425
  · exact erdos1011PriceN41S10A7L5EdgeRange422 (by omega) hJ hsub
  ·
    by_cases h : R < 427
    · exact erdos1011PriceN41S10A7L5EdgeRange425 (by omega) hJ hsub
    ·
      by_cases h : R < 429
      · exact erdos1011PriceN41S10A7L5EdgeRange427 (by omega) hJ hsub
      ·
        by_cases h : R < 430
        · exact erdos1011PriceN41S10A7L5EdgeRange429 (by omega) hJ hsub
        ·
          by_cases h : R < 431
          · exact erdos1011PriceN41S10A7L5EdgeRange430 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange431 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_18

end ProofLab.Erdos1011N41
