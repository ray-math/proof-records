import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange375
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange376
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange378
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange379
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange380
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange381

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_15 {R J : Nat}
    (hR : 375 ≤ R ∧ R < 382) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 376
  · exact erdos1011PriceN41S10A7L5EdgeRange375 (by omega) hJ hsub
  ·
    by_cases h : R < 378
    · exact erdos1011PriceN41S10A7L5EdgeRange376 (by omega) hJ hsub
    ·
      by_cases h : R < 379
      · exact erdos1011PriceN41S10A7L5EdgeRange378 (by omega) hJ hsub
      ·
        by_cases h : R < 380
        · exact erdos1011PriceN41S10A7L5EdgeRange379 (by omega) hJ hsub
        ·
          by_cases h : R < 381
          · exact erdos1011PriceN41S10A7L5EdgeRange380 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange381 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_15

end ProofLab.Erdos1011N41
