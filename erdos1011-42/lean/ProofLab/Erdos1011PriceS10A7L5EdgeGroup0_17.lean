import ProofLab.Erdos1011PriceS10A7L5EdgeRange405
import ProofLab.Erdos1011PriceS10A7L5EdgeRange408
import ProofLab.Erdos1011PriceS10A7L5EdgeRange411
import ProofLab.Erdos1011PriceS10A7L5EdgeRange413
import ProofLab.Erdos1011PriceS10A7L5EdgeRange415
import ProofLab.Erdos1011PriceS10A7L5EdgeRange419

theorem erdos1011PriceS10A7L5EdgeGroup0_17 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 422) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  by_cases h : R < 408
  · exact erdos1011PriceS10A7L5EdgeRange405 (by omega) hJ hsub
  ·
    by_cases h : R < 411
    · exact erdos1011PriceS10A7L5EdgeRange408 (by omega) hJ hsub
    ·
      by_cases h : R < 413
      · exact erdos1011PriceS10A7L5EdgeRange411 (by omega) hJ hsub
      ·
        by_cases h : R < 415
        · exact erdos1011PriceS10A7L5EdgeRange413 (by omega) hJ hsub
        ·
          by_cases h : R < 419
          · exact erdos1011PriceS10A7L5EdgeRange415 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A7L5EdgeRange419 (by omega) hJ hsub

#print axioms erdos1011PriceS10A7L5EdgeGroup0_17
