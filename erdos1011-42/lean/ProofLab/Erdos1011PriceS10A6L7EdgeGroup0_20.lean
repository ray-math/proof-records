import ProofLab.Erdos1011PriceS10A6L7EdgeRange477
import ProofLab.Erdos1011PriceS10A6L7EdgeRange478
import ProofLab.Erdos1011PriceS10A6L7EdgeRange479
import ProofLab.Erdos1011PriceS10A6L7EdgeRange480
import ProofLab.Erdos1011PriceS10A6L7EdgeRange483
import ProofLab.Erdos1011PriceS10A6L7EdgeRange485

theorem erdos1011PriceS10A6L7EdgeGroup0_20 {R J : Nat}
    (hR : 477 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  by_cases h : R < 478
  · exact erdos1011PriceS10A6L7EdgeRange477 (by omega) hJ hsub
  ·
    by_cases h : R < 479
    · exact erdos1011PriceS10A6L7EdgeRange478 (by omega) hJ hsub
    ·
      by_cases h : R < 480
      · exact erdos1011PriceS10A6L7EdgeRange479 (by omega) hJ hsub
      ·
        by_cases h : R < 483
        · exact erdos1011PriceS10A6L7EdgeRange480 (by omega) hJ hsub
        ·
          by_cases h : R < 485
          · exact erdos1011PriceS10A6L7EdgeRange483 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L7EdgeRange485 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L7EdgeGroup0_20
