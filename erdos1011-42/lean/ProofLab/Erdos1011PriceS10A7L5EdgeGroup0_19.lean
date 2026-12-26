import ProofLab.Erdos1011PriceS10A7L5EdgeRange433
import ProofLab.Erdos1011PriceS10A7L5EdgeRange435
import ProofLab.Erdos1011PriceS10A7L5EdgeRange437
import ProofLab.Erdos1011PriceS10A7L5EdgeRange438
import ProofLab.Erdos1011PriceS10A7L5EdgeRange439
import ProofLab.Erdos1011PriceS10A7L5EdgeRange440

theorem erdos1011PriceS10A7L5EdgeGroup0_19 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 442) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  by_cases h : R < 435
  · exact erdos1011PriceS10A7L5EdgeRange433 (by omega) hJ hsub
  ·
    by_cases h : R < 437
    · exact erdos1011PriceS10A7L5EdgeRange435 (by omega) hJ hsub
    ·
      by_cases h : R < 438
      · exact erdos1011PriceS10A7L5EdgeRange437 (by omega) hJ hsub
      ·
        by_cases h : R < 439
        · exact erdos1011PriceS10A7L5EdgeRange438 (by omega) hJ hsub
        ·
          by_cases h : R < 440
          · exact erdos1011PriceS10A7L5EdgeRange439 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A7L5EdgeRange440 (by omega) hJ hsub

#print axioms erdos1011PriceS10A7L5EdgeGroup0_19
