import ProofLab.Erdos1011PriceS10A7L5EdgeRange478
import ProofLab.Erdos1011PriceS10A7L5EdgeRange479
import ProofLab.Erdos1011PriceS10A7L5EdgeRange480
import ProofLab.Erdos1011PriceS10A7L5EdgeRange483
import ProofLab.Erdos1011PriceS10A7L5EdgeRange485
import ProofLab.Erdos1011PriceS10A7L5EdgeRange486

theorem erdos1011PriceS10A7L5EdgeGroup0_24 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  by_cases h : R < 479
  · exact erdos1011PriceS10A7L5EdgeRange478 (by omega) hJ hsub
  ·
    by_cases h : R < 480
    · exact erdos1011PriceS10A7L5EdgeRange479 (by omega) hJ hsub
    ·
      by_cases h : R < 483
      · exact erdos1011PriceS10A7L5EdgeRange480 (by omega) hJ hsub
      ·
        by_cases h : R < 485
        · exact erdos1011PriceS10A7L5EdgeRange483 (by omega) hJ hsub
        ·
          by_cases h : R < 486
          · exact erdos1011PriceS10A7L5EdgeRange485 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A7L5EdgeRange486 (by omega) hJ hsub

#print axioms erdos1011PriceS10A7L5EdgeGroup0_24
