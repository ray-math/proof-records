import ProofLab.Erdos1011PriceS10A6L5StarRange422
import ProofLab.Erdos1011PriceS10A6L5StarRange425
import ProofLab.Erdos1011PriceS10A6L5StarRange427
import ProofLab.Erdos1011PriceS10A6L5StarRange429
import ProofLab.Erdos1011PriceS10A6L5StarRange430
import ProofLab.Erdos1011PriceS10A6L5StarRange431

theorem erdos1011PriceS10A6L5StarGroup0_18 {R J : Nat}
    (hR : 422 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  by_cases h : R < 425
  · exact erdos1011PriceS10A6L5StarRange422 (by omega) hJ hsub
  ·
    by_cases h : R < 427
    · exact erdos1011PriceS10A6L5StarRange425 (by omega) hJ hsub
    ·
      by_cases h : R < 429
      · exact erdos1011PriceS10A6L5StarRange427 (by omega) hJ hsub
      ·
        by_cases h : R < 430
        · exact erdos1011PriceS10A6L5StarRange429 (by omega) hJ hsub
        ·
          by_cases h : R < 431
          · exact erdos1011PriceS10A6L5StarRange430 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L5StarRange431 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L5StarGroup0_18
