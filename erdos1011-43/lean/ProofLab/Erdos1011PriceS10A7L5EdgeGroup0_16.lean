import ProofLab.Erdos1011PriceS10A7L5EdgeRange382
import ProofLab.Erdos1011PriceS10A7L5EdgeRange383
import ProofLab.Erdos1011PriceS10A7L5EdgeRange384
import ProofLab.Erdos1011PriceS10A7L5EdgeRange392
import ProofLab.Erdos1011PriceS10A7L5EdgeRange397
import ProofLab.Erdos1011PriceS10A7L5EdgeRange401

theorem erdos1011PriceS10A7L5EdgeGroup0_16 {R J : Nat}
    (hR : 382 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  by_cases h : R < 383
  · exact erdos1011PriceS10A7L5EdgeRange382 (by omega) hJ hsub
  ·
    by_cases h : R < 384
    · exact erdos1011PriceS10A7L5EdgeRange383 (by omega) hJ hsub
    ·
      by_cases h : R < 392
      · exact erdos1011PriceS10A7L5EdgeRange384 (by omega) hJ hsub
      ·
        by_cases h : R < 397
        · exact erdos1011PriceS10A7L5EdgeRange392 (by omega) hJ hsub
        ·
          by_cases h : R < 401
          · exact erdos1011PriceS10A7L5EdgeRange397 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A7L5EdgeRange401 (by omega) hJ hsub

#print axioms erdos1011PriceS10A7L5EdgeGroup0_16
