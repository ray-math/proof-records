import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange377
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange379
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange381
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange382
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange383
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange387

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_12 {R J : Nat}
    (hR : 377 ≤ R ∧ R < 393) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 379
  · exact erdos1011PriceN41S10A6L7EdgeRange377 (by omega) hJ hsub
  ·
    by_cases h : R < 381
    · exact erdos1011PriceN41S10A6L7EdgeRange379 (by omega) hJ hsub
    ·
      by_cases h : R < 382
      · exact erdos1011PriceN41S10A6L7EdgeRange381 (by omega) hJ hsub
      ·
        by_cases h : R < 383
        · exact erdos1011PriceN41S10A6L7EdgeRange382 (by omega) hJ hsub
        ·
          by_cases h : R < 387
          · exact erdos1011PriceN41S10A6L7EdgeRange383 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange387 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_12

end ProofLab.Erdos1011N41
